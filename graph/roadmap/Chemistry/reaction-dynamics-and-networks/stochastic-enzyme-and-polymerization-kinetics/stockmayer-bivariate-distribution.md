# Stockmayer Bivariate Chain-Length–Composition Distribution

For a binary copolymer made under fixed instantaneous conditions, chains of length $x$ have compositions that scatter around the mean copolymer composition $F$ as a Gaussian of variance $F(1-F)\kappa/x$, with $\kappa$ fixed by the reactivity-ratio product, while lengths follow the most-probable distribution.

Model. Fix a feed with $X = [M_1]/[M_2] \in (0,\infty)$ and reactivity ratios $r_1, r_2 \ge 0$ in the terminal model of [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md). Along a growing chain the sequence of units is a Markov chain on $\{1,2\}$ with transition probabilities

$$
p_{11} = \frac{r_1 X}{1 + r_1 X}, \quad p_{12} = 1 - p_{11}, \qquad p_{22} = \frac{r_2}{r_2 + X}, \quad p_{21} = 1 - p_{22},
$$

which is irreducible because $p_{12}, p_{21} > 0$. Its stationary probability of unit $M_1$ is $F = p_{21}/(p_{12} + p_{21}) \in (0,1)$, which equals the Mayo–Lewis instantaneous composition $F_1$ of that feed. Assume chain growth stops after each added unit with a probability $1 - p \in (0,1]$ that does not depend on the sequence, independently of everything else, so the chain length $x$ has the most-probable distribution of [Flory–Schulz Most-Probable Molecular-Weight Distribution](flory-schulz-most-probable-distribution.md) and is independent of the sequence. For a chain of length $x$ let $Y_x$ be the mole fraction of $M_1$ in that chain minus $F$.

Theorem. Put $\lambda = p_{11} + p_{22} - 1 \in [-1,1)$ and

$$
\kappa = \frac{1 + \lambda}{1 - \lambda} = \sqrt{1 - 4F(1-F)(1 - r_1 r_2)} .
$$

Then, for any distribution of the first unit, $\sqrt{x}\, Y_x$ converges in distribution as $x \to \infty$ to a normal law with mean $0$ and variance $F(1-F)\kappa$ (a point mass at $0$ when $\kappa = 0$, which happens exactly when $r_1 = r_2 = 0$). Hence the joint law of length and composition is asymptotically the product of the geometric length law and a Gaussian in $Y$ of variance $F(1-F)\kappa/x$; in Stockmayer's continuum form the weight density is

$$
W(x, y) = \frac{x}{\nu^2} e^{-x/\nu} \sqrt{\frac{x}{2\pi F(1-F)\kappa}} \exp\Bigl(-\frac{x\, y^2}{2F(1-F)\kappa}\Bigr), \qquad \nu = \frac{1}{1-p},
$$

and the compositional spread of $x$-mers decreases like $x^{-1/2}$. Ideal copolymerization ($r_1 r_2 = 1$) gives $\kappa = 1$, the binomial value.

## Context

The Stockmayer distribution quantifies the intrinsic compositional heterogeneity of copolymers made without composition drift and is the starting point for understanding copolymer fractionation and blend compatibility.

## Depends on

- [Flory–Schulz Most-Probable Molecular-Weight Distribution](flory-schulz-most-probable-distribution.md)
- [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md)

## Proof depends on

- [Flory–Schulz Most-Probable Molecular-Weight Distribution](flory-schulz-most-probable-distribution.md)
- [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md)

## Expansion

The number of $M_1$ units in a chain of length $x$ is an additive functional of a two-state Markov chain, so the Markov-chain central limit theorem gives asymptotic normality with variance per unit $\sigma^2 = F(1-F)(1+\lambda)/(1-\lambda)$, obtained from the geometric decay $\lambda^k$ of the stationary autocorrelation of the indicator of $M_1$. The identity $(1+\lambda)/(1-\lambda) = \sqrt{1 - 4F(1-F)(1 - r_1 r_2)}$ is a rational-function computation after substituting the transition probabilities and $F$ (it can be checked at $r_1 r_2 = 1$, where $\lambda = 0$, and at $r_1 = r_2 = 0$, where $\lambda = -1$). Independence of length and sequence, together with the geometric length law, gives the product form, and the continuum density replaces the geometric weight fraction by its gamma-type limit $x\nu^{-2} e^{-x/\nu}$. Prerequisites are the central limit theorem for finite-state Markov chains with arbitrary initial law, the stationary distribution of a two-state chain, and the identification of $F$ with the Mayo–Lewis composition.

## Sources

- W. H. Stockmayer, Distribution of chain lengths and compositions in copolymers, J. Chem. Phys. 13 (1945) 199–207. [doi:10.1063/1.1724022](https://doi.org/10.1063/1.1724022)
