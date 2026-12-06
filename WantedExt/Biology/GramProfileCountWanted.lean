/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-! # Counting constrained substring profiles -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Biology.GramProfileCountWanted

abbrev Word (q n : ℕ) := Fin n → Fin q

abbrev Profile {q : ℕ} (S : Finset (List (Fin q))) := S → ℤ

def gram {q n : ℕ} (ℓ i : ℕ) (x : Word q n) : List (Fin q) :=
  ((List.ofFn x).drop i).take ℓ

def Admissible {q n : ℕ} (S : Finset (List (Fin q))) (ℓ : ℕ)
    (x : Word q n) : Prop :=
  ∀ i ∈ Finset.range (n + 1 - ℓ), gram ℓ i x ∈ S

def profile {q n : ℕ} (S : Finset (List (Fin q))) (ℓ : ℕ)
    (x : Word q n) : Profile S :=
  fun e => ((Finset.range (n + 1 - ℓ)).filter (fun i => gram ℓ i x = e.val)).card

def firstGram {q n : ℕ} (ℓ : ℕ) (x : Word q n) : List (Fin q) :=
  (List.ofFn x).take (ℓ - 1)

def lastGram {q n : ℕ} (ℓ : ℕ) (x : Word q n) : List (Fin q) :=
  (List.ofFn x).drop (n - (ℓ - 1))

def Closed {q n : ℕ} (ℓ : ℕ) (x : Word q n) : Prop :=
  firstGram ℓ x = lastGram ℓ x

def profiles {q : ℕ} (S : Finset (List (Fin q))) (ℓ n : ℕ)
    (P : Word q n → Prop) : Set (Profile S) :=
  {u | ∃ x, Admissible S ℓ x ∧ P x ∧ profile S ℓ x = u}

def profileSetoid {q : ℕ} (S : Finset (List (Fin q))) (ℓ n : ℕ)
    (P : Word q n → Prop) : Setoid {x : Word q n // Admissible S ℓ x ∧ P x} where
  r x y := profile S ℓ x.val = profile S ℓ y.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

def vertices {q : ℕ} (S : Finset (List (Fin q))) : Finset (List (Fin q)) :=
  S.biUnion fun e => {e.dropLast, e.tail}

def Arc {q : ℕ} (S : Finset (List (Fin q))) (v w : List (Fin q)) : Prop :=
  ∃ e ∈ S, e.dropLast = v ∧ e.tail = w

def StronglyConnected {q : ℕ} (S : Finset (List (Fin q))) : Prop :=
  ∀ v ∈ vertices S, ∀ w ∈ vertices S, Relation.ReflTransGen (Arc S) v w

/-- A simple directed cycle, including a loop as a cycle of length one. -/
def IsCycle {q : ℕ} (S : Finset (List (Fin q))) (c : List (List (Fin q))) : Prop :=
  ∃ h : 0 < c.length, c.Nodup ∧ (∀ v ∈ c, v ∈ vertices S) ∧
    ∀ i : Fin c.length,
      Arc S (c.get i) (c.get ⟨(i.val + 1) % c.length, Nat.mod_lt _ h⟩)

noncomputable def cycleLengths {q : ℕ} (S : Finset (List (Fin q))) : Finset ℕ :=
  by
    classical
    exact (Finset.range ((vertices S).card + 1)).filter fun m =>
      ∃ c, IsCycle S c ∧ c.length = m

noncomputable def cyclePeriod {q : ℕ} (S : Finset (List (Fin q))) : ℕ :=
  (cycleLengths S).lcm id

/-- Target minus source incidence; the two indicators cancel on loops. -/
def incidence {q : ℕ} (S : Finset (List (Fin q))) :
    Matrix (vertices S) S ℤ :=
  fun v e => (if e.val.tail = v.val then 1 else 0) -
    (if e.val.dropLast = v.val then 1 else 0)

def augmentedIncidence {q : ℕ} (S : Finset (List (Fin q))) :
    Matrix (Option (vertices S)) S ℤ :=
  fun r e => match r with
    | none => 1
    | some v => incidence S v e

def massVector {q : ℕ} (S : Finset (List (Fin q))) : Option (vertices S) → ℤ
  | none => 1
  | some _ => 0

def flows {q : ℕ} (S : Finset (List (Fin q))) (ℓ n : ℕ) : Set (Profile S) :=
  {u | (∀ e, 0 ≤ u e) ∧
    (augmentedIncidence S).mulVec u = fun r => (n + 1 - ℓ : ℕ) * massVector S r}

def positiveFlows {q : ℕ} (S : Finset (List (Fin q))) (ℓ n : ℕ) : Set (Profile S) :=
  {u | (∀ e, 0 < u e) ∧
    (augmentedIncidence S).mulVec u = fun r => (n + 1 - ℓ : ℕ) * massVector S r}

/-- Quasipolynomial on the admissible lengths; degree is the maximum constituent degree,
with zero constituents allowed and at least one nonzero constituent of degree `d`. -/
def Quasipolynomial (f : ℕ → ℕ) (ℓ p d : ℕ) (hp : 0 < p) : Prop :=
  ∃ a : Fin p → Polynomial ℚ,
    (∀ r, (a r).natDegree ≤ d) ∧
    (∃ r, a r ≠ 0 ∧ (a r).natDegree = d) ∧
    ∀ n, ℓ < n → (a ⟨n % p, Nat.mod_lt _ hp⟩).eval (n : ℚ) = (f n : ℚ)

/-- An eventual upper bound at all lengths and a positive eventual lower bound on a
subsequence whose substring counts are divisible by a positive integer. -/
def ThetaPrime (ℓ : ℕ) (f g : ℕ → ℝ) : Prop :=
  Asymptotics.IsBigO Filter.atTop f g ∧
    ∃ period : ℕ, 0 < period ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ n, N ≤ n → period ∣ (n + 1 - ℓ) → c * g n ≤ f n

noncomputable def profileCount {q : ℕ} (S : Finset (List (Fin q))) (ℓ : ℕ)
    (P : ∀ n, Word q n → Prop) (n : ℕ) : ℝ :=
  ((profiles S ℓ n (P n)).ncard : ℝ)

def powerGrowth (d : ℕ) (n : ℕ) : ℝ := (n : ℝ) ^ d

def unrestricted (q ℓ : ℕ) : Finset (List (Fin q)) :=
  Finset.univ.image (fun x : Word q ℓ => List.ofFn x)

/-- For a nonempty set `S` of length-`ℓ` words over an alphabet of size `q`, whose
restricted de Bruijn graph is strongly connected, the nonnegative and strictly positive
integral circulation counts are quasipolynomials of degree `|S| - |V(S)|`, with a common
period dividing the least common multiple of simple directed cycle lengths. Positive
circulations are realizable as closed-word profiles, and closed profiles are nonnegative
circulations. Both closed and all profiles have order `ThetaPrime` of this degree, as do
profiles with any prescribed initial vertex, terminal vertex, or equal initial and terminal
vertex. For the unrestricted alphabet the exponent is `q^ℓ - q^(ℓ-1)`.

The alphabet and substring length are positive. Word lengths satisfy `ℓ < n`; on this
domain `n + 1 - ℓ` is the substring count `n - ℓ + 1`. Zero quasipolynomial constituents
are permitted. Profile classes identify words exactly when their profiles agree.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A, Lemma 3.2, Theorem 3.3 and Corollary 3.4;
Section 4.B, Lemma 4.3, https://doi.org/10.48550/arXiv.1502.00517.
Published in ISIT (2015), 814–818, https://doi.org/10.1109/isit.2015.7282568. -/
public theorem_wanted gramProfileCount (q ℓ : ℕ) (hq : 0 < q) (hℓ : 0 < ℓ)
    (S : Finset (List (Fin q))) (hS : S.Nonempty) (hlen : ∀ e ∈ S, e.length = ℓ)
    (hconn : StronglyConnected S) :
    (∀ n, ℓ < n → ∀ x : Word q n, Admissible S ℓ x →
      ∑ e : S, profile S ℓ x e = (n - ℓ + 1 : ℕ)) ∧
    (∀ n, ℓ < n → ∀ P : Word q n → Prop,
      (profiles S ℓ n P).ncard = Nat.card (Quotient (profileSetoid S ℓ n P))) ∧
    (∀ n, ℓ < n → positiveFlows S ℓ n ⊆ profiles S ℓ n (Closed ℓ) ∧
      profiles S ℓ n (Closed ℓ) ⊆ flows S ℓ n) ∧
    (∃ p : ℕ, ∃ hp : 0 < p, p ∣ cyclePeriod S ∧
      Quasipolynomial (fun n => (positiveFlows S ℓ n).ncard) ℓ p
        (S.card - (vertices S).card) hp ∧
      Quasipolynomial (fun n => (flows S ℓ n).ncard) ℓ p
        (S.card - (vertices S).card) hp) ∧
    ThetaPrime ℓ (profileCount S ℓ (fun _ => Closed ℓ))
      (powerGrowth (S.card - (vertices S).card)) ∧
    ThetaPrime ℓ (profileCount S ℓ (fun _ _ => True))
      (powerGrowth (S.card - (vertices S).card)) ∧
    (∀ z ∈ vertices S,
      ThetaPrime ℓ (profileCount S ℓ (fun _ x => firstGram ℓ x = z))
        (powerGrowth (S.card - (vertices S).card))) ∧
    (∀ z' ∈ vertices S,
      ThetaPrime ℓ (profileCount S ℓ (fun _ x => lastGram ℓ x = z'))
        (powerGrowth (S.card - (vertices S).card))) ∧
    (∀ z ∈ vertices S,
      ThetaPrime ℓ (profileCount S ℓ (fun _ x => firstGram ℓ x = z ∧ lastGram ℓ x = z))
        (powerGrowth (S.card - (vertices S).card))) ∧
    ThetaPrime ℓ (profileCount (unrestricted q ℓ) ℓ (fun _ _ => True))
      (powerGrowth (q ^ ℓ - q ^ (ℓ - 1)))

end WantedExt.Biology.GramProfileCountWanted
