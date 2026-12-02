# Number-average and weight-average molar masses and dispersity

For a finite mixture of polymer chain classes, the number-average molar mass, the weight-average molar mass and their ratio, the dispersity, summarize how chain molar masses are spread. The source's "molecular weight" always means molar mass here.

## Convention

The source uses the term "molecular weight". Here its molecular-mass averages are expressed as **molar masses**, mass per amount of substance (for example g/mol), by the same fixed Avogadro scaling for every class; no mechanical force is intended. All molar masses $M_i$ are expressed in one common molar-mass unit. A class of $N_i$ chains has mass $N_iM_i/N_A$, where $N_A$ is the Avogadro constant, so the common factor cancels in the mass fractions below. The source calls the ratio defined below the "polydispersity index"; this page calls it the dispersity.

## Definition

Let $I$ be a finite index set of chain classes. For each $i \in I$ let:

- $N_i \in \mathbb{N}$ be the number of chains in class $i$;
- $M_i > 0$ be the molar mass of a chain in class $i$, in the common molar-mass unit.

Assume the counts are not all zero:

$$
\sum_{i \in I} N_i > 0.
$$

Classes with $N_i = 0$ are allowed; they contribute nothing to any of the sums below.

The **number-average molar mass** is

$$
M_n = \frac{\sum_{i \in I} N_i M_i}{\sum_{i \in I} N_i}.
$$

The **weight-average molar mass** is

$$
M_w = \frac{\sum_{i \in I} N_i M_i^2}{\sum_{i \in I} N_i M_i}.
$$

The **dispersity** is

$$
D = \frac{M_w}{M_n}.
$$

## Well-definedness

- The denominator of $M_n$ is $\sum_{i \in I} N_i$, which is positive by hypothesis.
- The denominator of $M_w$ is $\sum_{i \in I} N_i M_i$. Since every $N_i \ge 0$, $\sum_{i \in I} N_i > 0$ and every $M_i > 0$, this total is positive.
- The numerator of $M_n$ is the same positive sum $\sum_{i \in I} N_i M_i$, so $M_n > 0$.
- The numerator of $M_w$ is $\sum_{i \in I} N_i M_i^2$. The same positivity fact applied to the positive numbers $M_i^2$ gives $\sum_{i \in I} N_i M_i^2 > 0$, so $M_w > 0$.
- Since $M_n > 0$, the denominator of $D$ is nonzero, and $D > 0$.

So $M_n$, $M_w$ and $D$ are well-defined positive real numbers.

## Units

$M_n$ and $M_w$ carry the common molar-mass unit of the $M_i$: the counts $N_i$ are pure numbers, so $M_n$ is (count times molar mass) over count, and $M_w$ is (count times molar mass squared) over (count times molar mass). The dispersity $D$ is a ratio of two quantities in the same unit and is therefore dimensionless.

## Equivalent form of the weight average

Write the mass fraction of class $i$ as

$$
w_i = \frac{N_i M_i}{\sum_{j \in I} N_j M_j},
$$

which is well-defined because the denominator is positive. Then $w_i \ge 0$, $\sum_{i \in I} w_i = 1$, and

$$
M_w = \sum_{i \in I} w_i M_i.
$$

Thus $M_n$ weights each class molar mass by its share of the chains, while $M_w$ weights it by its share of the total mass.

## Depends on

- [Molar mass of a sample](../amount-of-substance-and-molar-mass/molar-mass.md)

## Proof depends on

- [For nᵢ ≥ 0 with ∑ nᵢ > 0 and Mᵢ > 0, the total mass is positive](../amount-of-substance-and-molar-mass/sum-amount-mul-molar-mass-pos.md)

## Sources

- [University of Cambridge DoITPoMS, Polymer Basics teaching and learning package, page "Molecular Weight"](https://www.doitpoms.ac.uk/tlplib/polymerbasics/mw.php), subsections "Number average molecular weight" (formula for $M_n$), "Weight average molecular weight" (formula for $M_w$) and "Polydispersity Index" (ratio $M_w / M_n$).
- [Engineering LibreTexts, Materials Science, TLP Library II, 16: Polymer Basics, 16.a10: Molecular Weight](https://eng.libretexts.org/Bookshelves/Materials_Science/TLP_Library_II/16%3A_Polymer_Basics/16.a10%3A_Molecular_Weight), the same text mirrored, same subsections.
