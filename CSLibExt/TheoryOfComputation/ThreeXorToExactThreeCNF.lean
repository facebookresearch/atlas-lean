/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Logics.Propositional.CNF.Basic
public import CSLibExt.Logics.Propositional.CNF.Semantics

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Four-clause gadget from 3-variable XOR constraints to exact 3-CNF

Define the XOR constraints, their four-clause gadgets, satisfaction counts,
and optimum counts, together with the canonical MAX-3SAT objective.
For a nonempty system with distinct variable indices below its variable bound,
prove clause structure, satisfaction equivalence, count and optimum transfer,
and agreement with the decoded MAX-3SAT objective.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4),
2001, proof of Theorem 6.1.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete

/-- **The MAX-3SAT objective.** The value of MAX-3SAT on an instance $x$ under an assignment $a$,
both bitstrings, is defined as follows. Suppose $x$ decodes, under the canonical bitstring
encoding, to a pair $(u, \varphi)$ of a bitstring $u$ and a CNF formula $\varphi$, and suppose
moreover that $|a| \le |x|$, that every literal of $\varphi$ has variable index less than $|u|$
and that every clause of $\varphi$ has at most $3$ literals. Then the value is the number of
clauses of $\varphi$, counted with multiplicity, that contain a literal $(v, b)$ with $a_v = b$,
where $a_v$ is the bit of $a$ at position $v$ (counting from $0$), read as false when
$v \ge |a|$. In every other case the value is $0$.

The length of $u$ is the number of variables, so the value reads only $a_v$ for $v < |u|$:
padding an assignment with trailing false bits, or padding an assignment of length at least
$|u|$ with arbitrary trailing bits, does not change its value as long as its length stays at
most $|x|$. -/
def max3SATVal (x : List Bool) (a : List Bool) : ℚ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := List Bool × Cslib.Logic.LegacyPL.CNF) x with
  | some (u, φ) =>
    if a.length ≤ x.length ∧
        (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
        ∀ clause ∈ φ, clause.length ≤ 3 then
      (φ.filter (fun clause =>
        clause.any (fun l => (fun v => a.getD v false) l.1 = l.2))).length
    else 0
  | none => 0

end MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete

namespace MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

/-- **Three-variable XOR constraints.** A constraint records three variable
indices `x₁, x₂, x₃` and a right-hand side bit `rhs`: the equation
`x₁ ⊕ x₂ ⊕ x₃ = rhs`. -/
structure XorConstraint where
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  rhs : Bool

/-- **Satisfaction of an XOR constraint.** An assignment `v : ℕ → Bool`
satisfies a constraint `c` when `v x₁ ⊕ v x₂ ⊕ v x₃ = rhs`. -/
def xorConstraintSat (v : ℕ → Bool) (c : XorConstraint) : Prop :=
  Bool.xor (Bool.xor (v c.x1) (v c.x2)) (v c.x3) = c.rhs

/-- **The four-clause gadget.** For a constraint `x₁ ⊕ x₂ ⊕ x₃ = b`, the gadget
is the four 3-clauses, one per violating assignment, each negating that
assignment's bits:
`(x₁ ∨ x₂ ∨ x₃ᵇ) ∧ (x₁ ∨ ¬x₂ ∨ ¬x₃ᵇ) ∧ (¬x₁ ∨ x₂ ∨ ¬x₃ᵇ) ∧ (¬x₁ ∨ ¬x₂ ∨ x₃ᵇ)`,
where `x₃ᵇ` is `x₃` if `b` is true and `¬x₃` otherwise. -/
def xorGadget (c : XorConstraint) : Cslib.Logic.LegacyPL.CNF :=
  [[(c.x1, true), (c.x2, true), (c.x3, c.rhs)],
   [(c.x1, true), (c.x2, false), (c.x3, !c.rhs)],
   [(c.x1, false), (c.x2, true), (c.x3, !c.rhs)],
   [(c.x1, false), (c.x2, false), (c.x3, c.rhs)]]

/-- **The CNF of an XOR system.** The formula of a list `S` of XOR constraints
is the concatenation of the gadgets, four clauses per constraint. -/
def xorSysCNF (S : List XorConstraint) : Cslib.Logic.LegacyPL.CNF :=
  S.flatMap xorGadget

/-- **Clauses satisfied by a list assignment.** For a CNF formula `φ` and a
bitstring `a`, read `a` as the assignment giving variable `v` the value `a[v]`
if `v < |a|` and false otherwise. The satisfied count is the number of clauses
of `φ`, counted with multiplicity, that contain a literal `(v, b)` whose
variable gets the value `b`. -/
def satisfiedCount (φ : Cslib.Logic.LegacyPL.CNF) (a : List Bool) : ℕ :=
  (φ.filter (fun C => C.any (fun l => a.getD l.1 false = l.2))).length

/-- **Equations of an XOR system satisfied by a list assignment.** The count is
the number of constraints of `S`, counted with multiplicity, whose equation
holds for the bitstring assignment read with `getD` (false past the end),
mirroring `satisfiedCount` on the CNF side. -/
def xorSysSatCount (S : List XorConstraint) (a : List Bool) : ℕ :=
  (S.filter (fun c =>
    decide (Bool.xor (Bool.xor (a.getD c.x1 false) (a.getD c.x2 false))
      (a.getD c.x3 false) = c.rhs))).length

open Classical in
/-- **Optimum of an XOR system.** The optimum of a system `S` over `n`
variables is the maximum, over all assignments `σ : Fin n → Bool`, of the
number of equations of `S` satisfied by the bitstring `List.ofFn σ`. -/
noncomputable def xorSysOpt (S : List XorConstraint) (n : ℕ) : ℚ :=
  Finset.max' (Finset.univ.image
    (fun σ : Fin n → Bool => (xorSysSatCount S (List.ofFn σ) : ℚ)))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

open Classical in
/-- **Optimum of a CNF formula.** The optimum of a formula `φ` over `n`
variables is the maximum, over all assignments `σ : Fin n → Bool`, of the
number of clauses of `φ` satisfied by the bitstring `List.ofFn σ`. -/
noncomputable def cnfOptVal (φ : Cslib.Logic.LegacyPL.CNF) (n : ℕ) : ℚ :=
  Finset.max' (Finset.univ.image
    (fun σ : Fin n → Bool => (satisfiedCount φ (List.ofFn σ) : ℚ)))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

private theorem gadget_structure (c : XorConstraint) :
    ∀ C ∈ xorGadget c,
      C.length = 3 ∧ ∀ l ∈ C, l.1 = c.x1 ∨ l.1 = c.x2 ∨ l.1 = c.x3 := by
  intro C hC
  simp only [xorGadget, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, true_and] <;>
    intro l hl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

private theorem gadget_sat (c : XorConstraint) (v : ℕ → Bool) :
    xorConstraintSat v c ↔
      ∀ C ∈ xorGadget c, Cslib.Logic.LegacyPL.CNFClause.Satisfies v C := by
  simp only [xorGadget, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Cslib.Logic.LegacyPL.CNFClause.satisfies_cons,
    Cslib.Logic.LegacyPL.CNFClause.satisfies_nil,
    Cslib.Logic.LegacyPL.CNFLiteral.satisfies_def, or_false]
  cases h1 : v c.x1 <;> cases h2 : v c.x2 <;>
    cases h3 : v c.x3 <;> cases hb : c.rhs <;>
    simp [xorConstraintSat, h1, h2, h3, hb]

open scoped Classical in
private theorem gadget_count (c : XorConstraint) (v : ℕ → Bool) :
    ((xorGadget c).filter (fun C => C.any (fun l => v l.1 == l.2))).length =
      3 + if xorConstraintSat v c then 1 else 0 := by
  cases h1 : v c.x1 <;> cases h2 : v c.x2 <;>
    cases h3 : v c.x3 <;> cases hb : c.rhs <;>
    simp [xorConstraintSat, xorGadget, h1, h2, h3, hb]

private theorem system_length (S : List XorConstraint) :
    (xorSysCNF S).length = 4 * S.length := by
  induction S with
  | nil => simp [xorSysCNF]
  | cons c S ih =>
    simp [xorSysCNF, List.flatMap_cons, xorGadget] at ih ⊢
    omega

private theorem system_count (S : List XorConstraint) (a : List Bool) :
    (satisfiedCount (xorSysCNF S) a : ℚ) =
      3 * (S.length : ℚ) + (xorSysSatCount S a : ℚ) := by
  classical
  induction S with
  | nil => simp [satisfiedCount, xorSysCNF, xorSysSatCount]
  | cons c S ih =>
    have hg : satisfiedCount (xorGadget c) a =
        3 + if xorConstraintSat (fun i => a.getD i false) c then 1 else 0 := by
      simpa only [satisfiedCount, Bool.beq_eq_decide_eq] using
        gadget_count c (fun i => a.getD i false)
    have happ : satisfiedCount (xorSysCNF (c :: S)) a =
        satisfiedCount (xorGadget c) a + satisfiedCount (xorSysCNF S) a := by
      simp [satisfiedCount, xorSysCNF, List.filter_append]
    rw [happ, Nat.cast_add, hg, ih]
    simp only [xorSysSatCount, List.filter_cons, List.length_cons]
    unfold xorConstraintSat
    split_ifs <;> simp_all <;> ring

private theorem optimum_transfer (S : List XorConstraint) (n : ℕ) :
    cnfOptVal (xorSysCNF S) n = 3 * (S.length : ℚ) + xorSysOpt S n := by
  classical
  unfold cnfOptVal xorSysOpt
  apply le_antisymm
  · apply Finset.max'_le
    intro q hq
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hq
    rw [system_count]
    exact add_le_add_right (Finset.le_max' (Finset.univ.image
      (fun σ : Fin n → Bool => (xorSysSatCount S (List.ofFn σ) : ℚ))) _
      (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)) _
  · obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp
      (Finset.max'_mem (Finset.univ.image
        (fun σ : Fin n → Bool => (xorSysSatCount S (List.ofFn σ) : ℚ)))
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    rw [← hσ, ← system_count]
    exact Finset.le_max' (Finset.univ.image
      (fun σ : Fin n → Bool => (satisfiedCount (xorSysCNF S) (List.ofFn σ) : ℚ))) _
      (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)

/-- **Four-clause gadget from 3-variable XOR constraints to exact 3-CNF.**
Let `S` be a nonempty list of XOR constraints over `n` variables, each over
three distinct variable indices below `n`, and let `Φ` be the concatenation of
the gadgets (`4` clauses per constraint). Then every gadget clause has exactly
three literals over its constraint's triple; an assignment satisfies a
constraint's equation iff it satisfies all four gadget clauses; a satisfying
assignment satisfies all four while a violating one satisfies exactly three
(falsifies exactly one); every length-`n` bitstring assignment satisfies
`3 * |S|` plus its satisfied-equation clauses of `Φ`; on every MAX-3SAT instance
`x` that decodes to a pair `(u, Φ)` with `|u| = n`, the MAX-3SAT objective
`MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal x a`
of every assignment `a` with `|a| ≤ |x|` equals `satisfiedCount Φ a`; and the
optima satisfy
`opt(Φ) = 3 * |S| + opt(S)`, i.e. the optimum fractions satisfy
`opt(Φ) / 4m = 1 - (1 - opt(S) / m) / 4` with `m = |S|`.

Nonemptiness of `S` is the source's implicit condition, since the transfer is
stated as fractions of the numbers of equations and clauses.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the
ACM 48(4), 2001, proof of Theorem 6.1. -/
public theorem three_xor_to_exact_three_cnf_gadget :
    ∀ (S : List XorConstraint) (n : ℕ),
      S ≠ [] →
      (∀ c ∈ S, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3) →
      (∀ c ∈ S, c.x1 < n ∧ c.x2 < n ∧ c.x3 < n) →
      (xorSysCNF S).length = 4 * S.length ∧
      (∀ c ∈ S, ∀ C ∈ xorGadget c,
        C.length = 3 ∧ ∀ l ∈ C, l.1 = c.x1 ∨ l.1 = c.x2 ∨ l.1 = c.x3) ∧
      (∀ c ∈ S, ∀ v : ℕ → Bool,
        xorConstraintSat v c ↔
          ∀ C ∈ xorGadget c, Cslib.Logic.LegacyPL.CNFClause.Satisfies v C) ∧
      (∀ c ∈ S, ∀ v : ℕ → Bool,
        (xorConstraintSat v c →
          ((xorGadget c).filter (fun C => C.any (fun l => v l.1 == l.2))).length
            = 4) ∧
        (¬ xorConstraintSat v c →
          ((xorGadget c).filter (fun C => C.any (fun l => v l.1 == l.2))).length
            = 3)) ∧
      (∀ a : List Bool, a.length = n →
        (satisfiedCount (xorSysCNF S) a : ℚ) =
          3 * (S.length : ℚ) + (xorSysSatCount S a : ℚ)) ∧
      (∀ x u a : List Bool,
        MetaMathlibExt.BitstringEncoding.bitDecode
            (α := List Bool × Cslib.Logic.LegacyPL.CNF) x = some (u, xorSysCNF S) →
          u.length = n → a.length ≤ x.length →
          MaxThreeSATMAXSNPComplete.max3SATVal x a = (satisfiedCount (xorSysCNF S) a : ℚ)) ∧
      cnfOptVal (xorSysCNF S) n = 3 * (S.length : ℚ) + xorSysOpt S n ∧
      cnfOptVal (xorSysCNF S) n / (4 * (S.length : ℚ)) =
        1 - (1 - xorSysOpt S n / (S.length : ℚ)) / 4
    := by
  classical
  intro S n hS _ hbound
  have hopt := optimum_transfer S n
  refine ⟨system_length S, fun c _ => gadget_structure c,
    fun c _ v => gadget_sat c v, ?_, fun a _ => system_count S a, ?_, hopt, ?_⟩
  · intro c _ v
    constructor <;> intro h <;> simp [gadget_count, h]
  · intro x u a hx hu ha
    have hvars : ∀ C ∈ xorSysCNF S, ∀ l ∈ C, l.1 < u.length := by
      intro C hC l hl
      obtain ⟨c, hc, hCc⟩ := List.mem_flatMap.mp hC
      rcases (gadget_structure c C hCc).2 l hl with h | h | h
      · simpa [h, hu] using (hbound c hc).1
      · simpa [h, hu] using (hbound c hc).2.1
      · simpa [h, hu] using (hbound c hc).2.2
    have hlen : ∀ C ∈ xorSysCNF S, C.length ≤ 3 := by
      intro C hC
      obtain ⟨c, _, hCc⟩ := List.mem_flatMap.mp hC
      exact (gadget_structure c C hCc).1.le
    unfold MaxThreeSATMAXSNPComplete.max3SATVal
    rw [hx]
    change (if _ then _ else _) = _
    rw [ite_eq_left ⟨ha, hvars, hlen⟩]
    rfl
  · have hm : (S.length : ℚ) ≠ 0 := by
      exact_mod_cast (List.length_pos_iff.mpr hS).ne'
    rw [hopt]
    field_simp [hm]
    ring

end MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
