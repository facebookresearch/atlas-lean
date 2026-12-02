# Dispersity is at least one, with equality exactly for a single occupied mass

For any finite molar-mass distribution with natural counts not all zero and positive molar masses in one common unit, let $M_n$, $M_w$ and $D=M_w/M_n$ be the [number-average molar mass, weight-average molar mass and dispersity](molar-mass-averages-and-dispersity.md). Then $M_w\ge M_n$, equivalently $D\ge1$, and $D=1$ if and only if $M_i=M_j$ for every pair of occupied classes ($N_i>0$ and $N_j>0$). Classes with zero count impose no equality condition.

## Setting

Let $I$ be a nonempty finite index set of chain classes. For each $i\in I$ let $N_i\in\mathbb{N}$ be the number of chains in class $i$ and $M_i>0$ its molar mass. All $M_i$ are expressed in one common molar-mass unit, for example $\mathrm{g\,mol^{-1}}$. Assume the counts are not all zero; classes with $N_i=0$ (absent classes) are allowed. Call class $i$ *occupied* when $N_i>0$.

Write

$$
S_0=\sum_{i\in I}N_i,\qquad S_1=\sum_{i\in I}N_iM_i,\qquad S_2=\sum_{i\in I}N_iM_i^2 .
$$

Here $S_0>0$ because the counts are natural numbers and not all zero, and $S_1>0$ because the counts are nonnegative with positive total and every $M_i>0$. As in [Number-average and weight-average molar masses and dispersity](molar-mass-averages-and-dispersity.md), the number-average molar mass, weight-average molar mass and dispersity are

$$
M_n=\frac{S_1}{S_0},\qquad M_w=\frac{S_2}{S_1},\qquad D=\frac{M_w}{M_n}=\frac{S_0S_2}{S_1^2}.
$$

Every denominator is nonzero: $S_0>0$, $S_1>0$, and $M_n>0$. The dispersity $D$ is dimensionless, because the molar-mass unit cancels, so its value does not depend on which common unit is chosen.

**Convention.** The source uses the traditional polymer term "molecular weight". In this page that quantity is a molar mass (mass per amount of substance). It is not a force.

## Statement

Under the hypotheses above:

1. $D\ge 1$, equivalently $M_w\ge M_n$.
2. $D=1$ if and only if all occupied classes share one molar mass, that is, $M_i=M_j$ for all $i,j\in I$ with $N_i>0$ and $N_j>0$.

Equivalently, in terms of the sums,

$$
\Bigl(\sum_{i\in I}N_iM_i\Bigr)^2\le\Bigl(\sum_{i\in I}N_i\Bigr)\Bigl(\sum_{i\in I}N_iM_i^2\Bigr),
$$

with equality exactly in the single-occupied-mass case. Absent classes impose no condition, because they contribute nothing to $S_0$, $S_1$ or $S_2$.

## Proof

Expand a double sum over $I\times I$:

$$
\sum_{i\in I}\sum_{j\in I}N_iN_j(M_i-M_j)^2=S_2S_0-2S_1^2+S_0S_2=2\bigl(S_0S_2-S_1^2\bigr).
$$

Each term $N_iN_j(M_i-M_j)^2$ is a product of nonnegative factors, so the left side is nonnegative and $S_1^2\le S_0S_2$. Since $S_1>0$ (apply the positive weighted-sum result to the real-valued counts, see [For nᵢ ≥ 0 with ∑ nᵢ > 0 and Mᵢ > 0, the total mass is positive](../amount-of-substance-and-molar-mass/sum-amount-mul-molar-mass-pos.md)), we can divide by $S_1^2>0$:

$$
D-1=\frac{S_0S_2-S_1^2}{S_1^2}=\frac{1}{2S_1^2}\sum_{i\in I}\sum_{j\in I}N_iN_j(M_i-M_j)^2\ge 0 .
$$

For the equality case, $D=1$ holds exactly when the double sum vanishes. A sum of nonnegative terms vanishes exactly when every term vanishes. The term for $(i,j)$ vanishes exactly when $N_i=0$, $N_j=0$, or $M_i=M_j$. Hence $D=1$ if and only if $M_i=M_j$ whenever $N_i>0$ and $N_j>0$. $\blacksquare$

## Example

Take two occupied classes with $N_1=N_2=1$, $M_1=1$ and $M_2=3$ (in a common unit). Then $S_0=2$, $S_1=4$ and $S_2=10$, so $M_n=2$, $M_w=5/2$ and $D=5/4>1$. Adding a third class with $N_3=0$ and any $M_3>0$ leaves all three averages unchanged.

## Depends on

- [Number-average and weight-average molar masses and dispersity](molar-mass-averages-and-dispersity.md)

## Proof depends on

- [Number-average and weight-average molar masses and dispersity](molar-mass-averages-and-dispersity.md)
- [For nᵢ ≥ 0 with ∑ nᵢ > 0 and Mᵢ > 0, the total mass is positive](../amount-of-substance-and-molar-mass/sum-amount-mul-molar-mass-pos.md)

## Sources

- [University of Cambridge DoITPoMS, Polymer Basics teaching and learning package, page "Molecular Weight", subsection "Polydispersity Index"](https://www.doitpoms.ac.uk/tlplib/polymerbasics/mw.php). This subsection gives the ratio $M_w/M_n$. The averages it uses are defined in the subsections "Number average molecular weight" and "Weight average molecular weight" on the same page. The same text appears at [LibreTexts, TLP Library II, 16.a10: Molecular Weight](https://eng.libretexts.org/Bookshelves/Materials_Science/TLP_Library_II/16%3A_Polymer_Basics/16.a10%3A_Molecular_Weight).
