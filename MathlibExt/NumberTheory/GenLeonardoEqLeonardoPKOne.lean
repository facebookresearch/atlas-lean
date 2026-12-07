/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GenLeonardo
public import MathlibExt.NumberTheory.LeonardoP

/-!
# Generalized Leonardo numbers as Leonardo p-numbers

For natural numbers $k$ and $n$, the generalized Leonardo number $L_{k,n}$ is the Leonardo
$p$-number $\mathcal{L}_{1,k}(n)$. The two initial values and the second-order recurrences
agree. The same comparison covers $k=0$, although the sources introduce the sequences for $k>0$.

## References

* Kantaphon Kuhapatanakul, *Note on the Generalized Leonardo Numbers*, The Fibonacci Quarterly
  62 (2024), no. 3, pp. 201–207, Section 1, p. 201.
  https://www.fq.math.ca/Papers/62-3/kuhapatanakul05292024.pdf
* Kantaphon Kuhapatanakul and Pongpol Ruankong, *On generalized Leonardo p-numbers*, Journal of
  Integer Sequences 27 (2024), Article 24.4.6, pp. 1–10, Definition 1 and the $p=1$ special case,
  p. 2. https://cs.uwaterloo.ca/journals/JIS/VOL27/Kuhapatanakul/kuha13.pdf
* K. Kuhapatanakul and J. Chobsorn, *On the generalized Leonardo numbers*, INTEGERS 22 (2022),
  Article A48, the source of the generalized Leonardo recurrence cited in both papers.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.LeonardoPWanted

/-- **Generalized Leonardo numbers as Leonardo $p$-numbers with $p = 1$.** For all natural numbers
$k$ and $n$, the generalized Leonardo number $L_{k,n}$ equals the generalized Leonardo $p$-number
$\mathcal{L}_{1,k}(n)$; both sequences start with $1, 1$ and satisfy the recurrence
$a_{n+2} = a_{n+1} + a_n + k$.

Source: Kuhapatanakul, *Note on the Generalized Leonardo Numbers*,
Fibonacci Quarterly 62.3 (2024), introduction; Kuhapatanakul and
Ruankong, *On generalized Leonardo p-numbers*, Journal of
Integer Sequences 27 (2024), Article 24.4.6. -/
public theorem genLeonardo_eq_leonardoPK_one (k n : ℕ) :
    genLeonardo (k : ℤ) n
      = MathlibExt.NumberTheory.LeonardoPWanted.leonardoPK 1 k n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [genLeonardo] using (leonardoPK_of_le 1 k 0 (Nat.zero_le 1)).symm
  | one => simpa only [genLeonardo] using (leonardoPK_of_le 1 k 1 le_rfl).symm
  | more n ih₀ ih₁ =>
    have h := leonardoPK_recurrence 1 k n
    rw [Nat.add_comm 1 n] at h
    rw [genLeonardo, ih₀, ih₁, h]

end MetaMathlibExt
