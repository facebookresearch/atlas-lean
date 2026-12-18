/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FoldedReedSolomon
public import Mathlib.Algebra.Field.ZMod

/-!
# Changing coordinates in additive-folded Reed–Solomon words

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a)–(c), pp. 368–369, asks for the prime-field
folding equivalence at prescribed starts. Here an explicit recursive coordinate change is
developed for general regular starts; the later decoding tasks are not claimed.
-/

public section

namespace Cslib.CodingTheory.AdditiveFold

open Polynomial

/-- **Weighted forward difference of a polynomial.**
Over any field $F$, define $L(f)$ by multiplying $X$ by the increment $f(X+1)-f(X)$. The
operator is linear over $F$, so its $t$th power is an endomorphism too; power zero means the
identity.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a), p. 368, defines $L(f)=X(f(X+1)-f(X))$ over
the prime field. Here the same formula defines a linear endomorphism over any field. -/
@[expose] noncomputable def op (F : Type*) [Field F] : Module.End F F[X] where
  toFun f := X * (f.comp (X + 1) - f)
  map_add' f g := by simp only [add_comp]; ring
  map_smul' c f := by simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply]; ring

/-- **Value of the difference operator.**
For a field $F$, a polynomial $f$ over $F$ and $x\in F$, evaluating $L(f)$ at $x$ requires only
$f(x)$ and $f(x+1)$; the weight multiplying their difference is $x$. Here $L(f)$ is $X$ times
the increment $f(X+1)-f(X)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a), p. 368, defines the polynomial operator
over the prime field. Here its evaluation identity is recorded over an arbitrary field. -/
theorem eval_op {F : Type*} [Field F] (f : F[X]) (x : F) :
    ((op F) f).eval x = x * (f.eval (x + 1) - f.eval x) := by simp [op, eval_comp]

/-- **Regular block start.**
For $a$ in a field and width $m$, require $a+j\ne0$ whenever $j+1<m$. Thus the weight at the
last sample need not be invertible, and widths zero and one have no conditions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a), p. 368, uses integer starts $1\le a\le
p-m$ over the prime field. The condition that just the adjacent weights be nonzero is
introduced here, including vacuous small widths. -/
@[expose] def Regular {F : Type*} [Field F] (a : F) (m : ℕ) : Prop :=
  ∀ j : ℕ, j + 1 < m → a + j ≠ 0

private def recover {F : Type*} [Field F] {m : ℕ} (a u : F) (d : Fin m → F) : Fin (m + 1) → F :=
  Fin.induction u (fun i prev ↦ prev + d i / (a + i.val))

private def step {F : Type*} [Field F] (a : F) (m : ℕ) (h : Regular a (m + 1)) :
    (Fin (m + 1) → F) ≃ₗ[F] F × (Fin m → F) where
  toFun x := (x 0, fun i ↦ (a + i.val) * (x i.succ - x i.castSucc))
  invFun z := recover a z.1 z.2
  left_inv x := by
    funext j
    let d (i : Fin m) := (a + i.val) * (x i.succ - x i.castSucc)
    change recover a (x 0) d j = x j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [recover, Fin.induction_succ]
      change recover a (x 0) d i.castSucc + d i / _ = _
      rw [ih]; dsimp [d]; field_simp [h i.val (by omega)]; ring
  right_inv z := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      change (a + i.val) * (recover a z.1 z.2 i.succ - recover a z.1 z.2 i.castSucc) = z.2 i
      simp only [recover, Fin.induction_succ, add_sub_cancel_left]
      field_simp [h i.val (by omega)]
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i; simp only [Pi.add_apply, Prod.snd_add]; ring
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      change (a + i.val) * (c * x i.succ - c * x i.castSucc) =
        c * ((a + i.val) * (x i.succ - x i.castSucc))
      ring

/-- **Invertible coordinate change on one block.**
For a field $F$, a width $m$ and regular start $a\in F$, retain the first sample and recursively
transform the shorter block of weighted differences. The inverse recovers each next sample from
the preceding sample by adding its recovered difference divided by $a+j$. A start is regular
when $a+j\ne0$ for every adjacent pair of sample positions $j,j+1$ in its block.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a), p. 368, asks for existence of an
invertible linear map at the specified prime-field starts. The recursive map and division-based
inverse at any regular field start are constructed here. -/
noncomputable def blockEquiv {F : Type*} [Field F] (a : F) :
    (m : ℕ) → Regular a m → (Fin m → F) ≃ₗ[F] (Fin m → F)
  | 0, _ => LinearEquiv.refl F _
  | m + 1, h => (step a m h).trans <|
    ((LinearEquiv.refl F F).prodCongr (blockEquiv a m (fun j hj ↦ h j (by omega)))).trans
      (Fin.consLinearEquiv F (fun _ ↦ F))

/-- **Forward and inverse recursion on arbitrary blocks.**
For a regular width-$m+1$ block at $a$ in a field $F$, the forward step retains the first
coordinate and transforms the $m$ weighted adjacent differences. Conversely, given any output
word, invert the shorter transform on its tail. Its recovered differences together with the
first output determine all input samples by the displayed one-step recurrence. A start is
regular when $a+j\ne0$ for every adjacent pair of sample positions $j,j+1$ in its block.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a), p. 368, asks for an invertible map, not a
recursion. Here the two recurrences are proved on arbitrary input and output blocks at regular
starts. -/
theorem block_recursion {F : Type*} [Field F] (a : F) (m : ℕ) (h : Regular a (m + 1))
    (x z : Fin (m + 1) → F) :
    let B := blockEquiv a m (fun j hj ↦ h j (by omega))
    let y := (blockEquiv a (m + 1) h).symm z
    let d := B.symm (Fin.tail z)
    blockEquiv a (m + 1) h x = Fin.cons (α := fun _ ↦ F) (x 0)
      (B (fun i ↦ (a + i.val) * (x i.succ - x i.castSucc))) ∧
    y 0 = z 0 ∧ ∀ i : Fin m, y i.succ = y i.castSucc + d i / (a + i.val) := by
  refine ⟨rfl, rfl, fun i ↦ ?_⟩
  exact Fin.induction_succ (motive := fun _ ↦ F) (z 0)
    (fun t v ↦ v + (blockEquiv a m (fun j hj ↦ h j (by omega))).symm (Fin.tail z) t /
      (a + t.val)) i

/-- **A sample block becomes a column of iterated differences.**
Let $F$ be a field, $f\in F[X]$, and $a$ a regular start for width $m$. At each $t<m$ the
transformed block of values $f(a+j)$ has entry $(L^t f)(a)$. No degree restriction on $f$ is
needed. A start is regular when $a+j\ne0$ for every adjacent pair of sample positions $j,j+1$ in
its block.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a), p. 368, asks that one map send prime-field
sample vectors to iterates for every polynomial. The proof here works over any field at a
regular start. -/
theorem blockEquiv_eval {F : Type*} [Field F] (a : F) (m : ℕ) (h : Regular a m) (f : F[X])
    (t : Fin m) : blockEquiv a m h (fun j ↦ f.eval (a + j.val)) t = ((op F ^ t.val) f).eval a := by
  induction m generalizing f with
  | zero => exact t.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · change f.eval (a + (0 : ℕ)) = _; simp
    · let hm : Regular a m := fun j hj ↦ h j (by omega)
      change blockEquiv a m hm (fun j ↦ (a + j.val) *
        (f.eval (a + (j.succ.val : F)) - f.eval (a + (j.castSucc.val : F)))) i = _
      have hd (j : Fin m) : (a + j.val) *
          (f.eval (a + (j.succ.val : F)) - f.eval (a + (j.castSucc.val : F))) =
          ((op F) f).eval (a + j.val) := by simp [eval_op, add_assoc]
      rw [show (fun j : Fin m ↦ (a + j.val) *
        (f.eval (a + (j.succ.val : F)) - f.eval (a + (j.castSucc.val : F)))) = _ from funext hd,
        ih hm ((op F) f) i]
      rw [Fin.val_succ, pow_succ]; rfl

/-- **Coordinatewise linear change of block alphabet.**
For starts $a_i$ in a field $F$, suppose each length-$m$ block is regular. On words of $N$
blocks, apply the local linear equivalence separately at every start. This map and its inverse
act on all received words, not only polynomial evaluations. A start is regular when $a+j\ne0$
for every adjacent pair of sample positions $j,j+1$ in its block.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(b), p. 368, defines the coordinatewise
transformation on the specified prime-field schedule. Here it is a linear equivalence on all
words for arbitrary regular starts. -/
noncomputable def wordEquiv {F : Type*} [Field F] {N : ℕ} (a : Fin N → F) (m : ℕ)
    (h : ∀ i, Regular (a i) m) : (Fin N → Fin m → F) ≃ₗ[F] (Fin N → Fin m → F) :=
  LinearEquiv.piCongrRight (fun i ↦ blockEquiv (a i) m (h i))

/-- **Block Hamming isometry.**
For a field with decidable equality, $N$ starts $a_i$ regular at width $m$, and any two words
$x,y$ of $N$ blocks, the block Hamming distance is unchanged by the coordinate change. A block
contributes one mismatch regardless of how many entries in it disagree. A start is regular when
$a+j\ne0$ for every adjacent pair of sample positions $j,j+1$ in its block.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(b), p. 368, asks for equality of block Hamming
distances under the prime-field map. Here it is proved for arbitrary regular starts over a
field. -/
theorem hammingDist_wordEquiv {F : Type*} [Field F] [DecidableEq F] {N : ℕ} (a : Fin N → F)
    (m : ℕ) (h : ∀ i, Regular (a i) m) (x y : Fin N → Fin m → F) :
    hammingDist (wordEquiv a m h x) (wordEquiv a m h y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  exact Finset.filter_congr fun i _ ↦ not_congr (blockEquiv (a i) m (h i)).injective.eq_iff

/-- **Additively folded evaluation code.**
Over a field $F$, let $a_i$ be $N$ starts, $m$ the block width, and $k$ a strict polynomial
degree limit. Fold ordinary Reed–Solomon evaluations at points $a_i+j$, $0\le j<m$; the result
is a linear subspace of the block-word space. The definition permits repeated points.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5, p. 368, defines additive folding at the
disjoint blocks of the nonzero prime-field elements, with $1\le k<p$. The subspace defined here
also permits general fields and repeated evaluation points. -/
noncomputable def evaluationCode {F : Type*} [Field F] {N : ℕ} (a : Fin N → F) (m k : ℕ) :=
  (ReedSolomon.code (fun t : Fin (N * m) ↦ a t.divNat + t.modNat.val) k).map
    FoldedReedSolomon.foldWord.toLinearMap

/-- **Iterated-difference code.**
Over a field $F$, for $N$ starts $a_i$, block width $m$ and strict degree limit $k$, evaluate
$L^t f$ at $a_i$ for $0\le t<m$ and $\deg f<k$. These words form a linear subspace. Here $L(f)$
is $X$ times the increment $f(X+1)-f(X)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(c), p. 369, defines the iterated-difference
encoding at the prescribed prime-field starts. Here its image is defined as a linear subspace
with arbitrary starts and degree cutoff. -/
noncomputable def operatorCode {F : Type*} [Field F] {N : ℕ} (a : Fin N → F) (m k : ℕ) :=
  (degreeLT F k).map (LinearMap.pi (fun i : Fin N ↦ LinearMap.pi (fun t : Fin m ↦
    (aeval (a i)).toLinearMap.comp (op F ^ t.val))))

/-- **The coordinate change sends each folded encoding to its iterated differences.**
Over a field $F$, let $a_i$ be $N$ starts, each regular at width $m$, and let $f\in F[X]$ be any
polynomial. Fold the evaluations of $f$ at the points $a_i+j$, $0\le j<m$, into $N$ blocks and
apply the blockwise coordinate change. The result is the word whose entry at block $i$ and
position $t<m$ is $(L^t f)(a_i)$. No degree restriction on $f$ is needed. A start is regular
when $a+j\ne0$ for every adjacent pair of sample positions $j,j+1$ in its block. Here $L(f)$ is
$X$ times the increment $f(X+1)-f(X)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(c), p. 369, asks to prove $C′=M\circ C$ for
the prime-field schedule and polynomials of degree below $k$. Here the identity is proved over
any field with regular starts, for every polynomial. -/
theorem wordEquiv_foldWord_encode {F : Type*} [Field F] {N : ℕ} (a : Fin N → F) (m : ℕ)
    (h : ∀ i, Regular (a i) m) (f : F[X]) :
    wordEquiv a m h (FoldedReedSolomon.foldWord
      (ReedSolomon.encode (fun t : Fin (N * m) ↦ a t.divNat + t.modNat.val) f)) =
      fun i t ↦ ((op F ^ t.val) f).eval (a i) := by
  funext i t
  change blockEquiv (a i) m _ (fun j ↦ f.eval (a (finProdFinEquiv (i, j)).divNat +
    ((finProdFinEquiv (i, j)).modNat.val : F))) t = _
  have eqj (j : Fin m) := (finProdFinEquiv : Fin N × Fin m ≃ _).symm_apply_apply (i, j)
  have hrow (j : Fin m) : (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst (eqj j)
  have hcol (j : Fin m) : (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd (eqj j)
  simp only [hrow, hcol]
  exact blockEquiv_eval (a i) m (h i) f t

/-- **Image of the folded code.**
Over a field $F$, for $N$ regular starts at width $m$, transforming the entire additive-folded
code of polynomials of degree below $k$ gives exactly the iterated-difference code with the same
starts and degree bound. This is an equality of linear subspaces. A start is regular when
$a+j\ne0$ for every adjacent pair of sample positions $j,j+1$ in its block. Here $L(f)$ is $X$
times the increment $f(X+1)-f(X)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(c), p. 369, asks to prove $C′=M\circ C$ for
the prime-field schedule; that encoder identity is `wordEquiv_foldWord_encode`. Here the
resulting equality of image subspaces is proved over any field with regular starts. -/
theorem map_evaluationCode {F : Type*} [Field F] {N : ℕ} (a : Fin N → F) (m k : ℕ)
    (h : ∀ i, Regular (a i) m) :
    (evaluationCode a m k).map (wordEquiv a m h).toLinearMap = operatorCode a m k := by
  unfold evaluationCode operatorCode ReedSolomon.code
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro f
  refine (wordEquiv_foldWord_encode a m h f).trans ?_
  funext i t
  simp [LinearMap.pi_apply]

/-- **Regularity of the prime-field folding schedule.**
For prime $p$ and a positive divisor $m$ of $\max\{p-1,0\}$, the standard $N=\max\{p-1,0\}/m$
blocks start at $1+mi$ for $0\le i<N$. Every required weight is nonzero in $\mathbb F_p$. The
subtraction in $\max\{p-1,0\}$ is natural subtraction, exact here since a prime is at least two.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a)–(c), pp. 368–369 (the specified block
starts). -/
theorem regular_prime_starts {p m : ℕ} [Fact p.Prime] (hm : m ∣ p - 1)
    (i : Fin ((p - 1) / m)) : Regular (((1 + m * i.val : ℕ) : ZMod p)) m := by
  intro j hj
  rw [← Nat.cast_add]
  apply mt (ZMod.natCast_eq_zero_iff (1 + m * i.val + j) p).mp
  apply Nat.not_dvd_of_pos_of_lt (by omega)
  have hb := Nat.mul_le_mul_left m i.isLt
  have hprod := Nat.mul_div_cancel' hm
  rw [Nat.mul_succ] at hb
  omega

/-- **Equivalence for the standard prime-field schedule.**
Fix prime $p$, a positive divisor $m$ of $\max\{p-1,0\}$, and degree limit $k$. For the
$N=\max\{p-1,0\}/m$ starts $1+mi$, the displayed linear equivalence preserves block Hamming
distance on all received words, sends the additive-folded encoding of every polynomial $f$ to
the word of values $(L^t f)(1+mi)$, and maps the additive-folded polynomial code onto the
iterated-$L$ code. Here $\max\{p-1,0\}$ is an exact natural subtraction. The equivalence itself
works for every $k$. Here $L(f)$ is $X$ times the increment $f(X+1)-f(X)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.5(a)–(c), pp. 368–369, asks for equivalence when
$m\mid(p-1)$ and $1\le k<p$. Here the standard-schedule isometry and code-image result allow
arbitrary degree cutoff; list decoding to capacity is not asserted.
-/
theorem prime_schedule_equivalence {p m : ℕ} [Fact p.Prime] (hm : m ∣ p - 1) (k : ℕ) :
    let a (i : Fin ((p - 1) / m)) : ZMod p := ((1 + m * i.val : ℕ) : ZMod p)
    let M := wordEquiv a m (regular_prime_starts hm)
    (∀ x y, hammingDist (M x) (M y) = hammingDist x y) ∧
      (∀ f : (ZMod p)[X], M (FoldedReedSolomon.foldWord (ReedSolomon.encode
        (fun t : Fin ((p - 1) / m * m) ↦ a t.divNat + t.modNat.val) f)) =
          fun i t ↦ ((op (ZMod p) ^ t.val) f).eval (a i)) ∧
      (evaluationCode a m k).map M.toLinearMap = operatorCode a m k :=
  ⟨hammingDist_wordEquiv _ _ _, wordEquiv_foldWord_encode _ _ _, map_evaluationCode _ _ _ _⟩

end Cslib.CodingTheory.AdditiveFold
