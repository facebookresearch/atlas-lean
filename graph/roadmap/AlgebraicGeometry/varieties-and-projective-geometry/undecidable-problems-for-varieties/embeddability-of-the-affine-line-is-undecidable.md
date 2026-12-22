# Embeddability of the affine line in a real algebraic variety is undecidable

No algorithm decides, given polynomial equations with integer coefficients defining an affine algebraic variety over $\mathbb{R}$, whether the affine line embeds in it.

**Setting (Kanel-Belov, Chilikov, Ivanov-Pogodaev, Malev, Plotkin, Yu and Zhang).** An affine variety $\mathscr{B}$ over a field $K$ of characteristic zero is given by generators and relations, that is, as the zero set in affine space of an explicit finite system of polynomial equations; the input of the decision problem is this system. The *embeddability problem* for a variety $A$ asks whether there is an embedding of $A$ in $\mathscr{B}$. The varieties constructed in the proof are defined by polynomials with integer coefficients.

**Theorem (Kanel-Belov and Chilikov).** Over $\mathbb{R}$, the problem of embeddability of the affine line $\mathbb{A}^1$ in an arbitrary algebraic variety $\mathscr{B}$ given by generators and relations is undecidable; hence the general embedding problem over $\mathbb{R}$ is undecidable (Theorem 3.5 of arXiv:2008.09788v2).

For affine spaces the source shows, over a field $K$ of characteristic zero, that there is a positive integer $s$ for which the embeddability of the affine space $\mathbb{A}^s$ over $K$ in an arbitrary algebraic variety $\mathscr{B}$ given by generators and relations is undecidable (Theorem 3.7 of arXiv:2008.09788v2). The section works over $\mathbb{C}$, the special case $K = \mathbb{C}$, and notes that the proof is valid for any field $K$ of characteristic zero.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Lagrange's four-square theorem](../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)
- [An explicit polynomial Pell lift of a nonzero integer](pell-block-nonzero-integer-lift.md)
- [A constant Pell parameter other than ±1 forces a constant solution](pell-block-constant-parameter.md)
- [A nonzero constant linked Pell parameter forces earlier parameters to be constant](linked-pell-parameter-constancy.md)

## Expansion

For each index $1\le i\le s$, where $s$ is the number of unknowns of the Diophantine polynomial $Q$, use a block with equations $X_i^2-(T^2-1)Y_i^2=1$, $Y_i-(T-1)Z_i=V_i$, and $V_iU_i=1$, sharing the parameter $T$. The unit equation forces $V_i$ to be a nonzero constant, and the explicit lift realizes any prescribed tuple of nonzero integers for any nonconstant $T$. The converse still requires Denef’s classification of all polynomial solutions of $X^2-(T^2-1)Y^2=1$ over $F[t]$ for a characteristic-zero field $F$ and nonconstant $T$. In particular, the classification must be used to show that the constant residue $V_i$ of $Y_i$ modulo $T-1$ is an integer, not merely that the displayed lifts have integer residues.

For the real reduction, the equation $T=S^2+2$ rules out $T=\pm1$ over $\mathbb R[t]$. If $T$ is constant, $S$ is constant and so is each block by [A constant Pell parameter other than ±1 forces a constant solution](pell-block-constant-parameter.md), which applies because $T=S^2+2\neq\pm1$. If $T$ is nonconstant, the integer-residue step must identify the tuple $(V_1,\ldots,V_s)$ with nonzero integers. The reduction appends $Q(\sigma,V_1,\ldots,V_s)=0$, with integer parameters $\sigma$, to define $\mathscr B'_{\sigma}$. A nonzero integer solution gives a closed embedding of the line using the lifts with $S=t$, so projection onto $S$ recovers the parameter. In the other direction, the absence of a nonzero integer solution forces every polynomial map from the line to be constant and hence rules out a line embedding; it does not force the variety to be zero-dimensional. The construction and both implications still need a dedicated statement.

The arithmetic reduction starts from an undecidable halting set, uses the Davis–Putnam–Robinson–Matiyasevich theorem to obtain a polynomial over the natural numbers, and uses four squares to replace natural-number unknowns by integer unknowns. The passage to nonzero integer unknowns still needs an explicit reduction: each unrestricted integer can be represented by the difference of two nonzero integers.

Over $\mathbb C$, the real exclusion of $T=\pm1$ does not apply. At either exceptional value the Pell equation forces $X_i=\pm1$ but imposes no condition on $Y_i$; the other two equations give $Y_i=(T-1)Z_i+V_i$ and $U_i=1/V_i$ for arbitrary polynomial $Z_i$ and nonzero constant $V_i$. The backward-constancy lemma for linked copies handles only the consequence of a nonzero constant $T_N$ with $N\ge2$. The affine-space result still needs the linked-copy construction and both directions of its reduction, including the exceptional fibers, the behavior of subsequent blocks when one linking factor vanishes, and the extension from $\mathbb C$ to arbitrary characteristic-zero fields asserted in Theorem 3.7.

## Sources

- A. Kanel-Belov, A. Chilikov, I. Ivanov-Pogodaev, S. Malev, E. Plotkin, J.-T. Yu and W. Zhang, "Nonstandard Analysis, Deformation Quantization and Some Logical Aspects of (Non)Commutative Algebraic Geometry", *Mathematics* 8(10), 2020, article 1694, doi:[10.3390/math8101694](https://doi.org/10.3390/math8101694); read as arXiv:2008.09788v2 ([arXiv](https://arxiv.org/abs/2008.09788v2)), whose numbering is used: Section 3.2 (the real and complex cases), Lemmas 3.3 and 3.4, Theorems 3.5 and 3.7.
- A. Ya. Kanel'-Belov and A. A. Chilikov, "On the Algorithmic Undecidability of the Embeddability Problem for Algebraic Varieties over a Field of Characteristic Zero", *Mathematical Notes* 106:299–302, 2019, doi:[10.1134/S0001434619070332](https://doi.org/10.1134/S0001434619070332), the original announcement; not read, cited beside the source above.
