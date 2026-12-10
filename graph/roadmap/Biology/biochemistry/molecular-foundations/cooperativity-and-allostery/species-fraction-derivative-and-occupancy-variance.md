# Species-fraction derivative and occupancy variance of a binding polynomial

For any Adair binding polynomial with $\beta_0 = 1$ and $\beta_N > 0$, fractional saturation lies strictly between $0$ and $1$ at every positive free ligand concentration, each species fraction obeys $x\,dp_i/dx = p_i(i - \langle i \rangle)$, and the logarithmic slope of mean occupancy equals the strictly positive variance of the number of bound ligands.

**Setting.** Let $P(x) = \sum_{i=0}^N \beta_i x^i$ be an [Adair binding polynomial](adair-binding-polynomial.md) ($N \ge 1$, $\beta_0 = 1$, $\beta_i \ge 0$, $\beta_N > 0$) with fixed coefficients, species fractions $p_i(x) = \beta_i x^i / P(x)$, mean occupancy $\langle i \rangle(x)$, fractional saturation $Y(x) = \langle i \rangle(x)/N$, and occupancy variance

$$
\operatorname{Var}(i)(x) = \sum_{i=0}^N \big(i - \langle i \rangle(x)\big)^2 p_i(x) = \sum_{i=0}^N i^2 p_i(x) - \langle i \rangle(x)^2.
$$

**Lemma.** For every $x > 0$:

1. *Strict bounds and smoothness.* $P(x) > 1$, $p_0(x) > 0$, $p_N(x) > 0$, and $0 < Y(x) < 1$. Moreover, $p_0, \dots, p_N$, $\langle i \rangle$, and $Y$ are smooth functions of $x > 0$ (and of $\ln x \in \mathbb{R}$).

2. *Species-fraction derivative.* For each $i \in \{0, \dots, N\}$,

    $$
    \frac{dp_i}{d\ln x} = x\,\frac{dp_i}{dx} = p_i(x)\big(i - \langle i \rangle(x)\big).
    $$

3. *Fluctuation–response identity.*

    $$
    \frac{d\langle i \rangle}{d\ln x} = x\,\frac{d\langle i \rangle}{dx} = \frac{d^2 \ln P}{d(\ln x)^2} = \operatorname{Var}(i)(x) > 0,
    $$

    and in particular $dY / d\ln x = \operatorname{Var}(i)(x) / N > 0$.

## Depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)

## Proof depends on

- [Mean occupancy as a logarithmic derivative of the binding polynomial](mean-occupancy-as-logarithmic-derivative.md)

## Proof sketch

For $x > 0$, $\beta_0 = 1 > 0$ and $\beta_N x^N > 0$ imply $P(x) \ge 1 + \beta_N x^N > 1$, $p_0(x) > 0$, and $p_N(x) > 0$. Since $0 \le i \le N$ for every $i$, with $p_0(x) > 0$ and $p_N(x) > 0$, we have $0 < N p_N(x) \le \langle i \rangle(x) \le N(1 - p_0(x)) < N$, giving $0 < Y(x) < 1$; smoothness follows because $P(x) > 0$ is a polynomial. Differentiating $p_i(x) = \beta_i x^i / P(x)$ by the quotient rule and applying [mean occupancy as a logarithmic derivative](mean-occupancy-as-logarithmic-derivative.md) gives

$$
x\,\frac{dp_i}{dx} = \frac{i \beta_i x^i P(x) - \beta_i x^i \cdot x P'(x)}{P(x)^2} = p_i(x)\big(i - \langle i \rangle(x)\big),
$$

which is part 2. Multiplying by $i$ and summing over $i = 0, \dots, N$ yields

$$
\frac{d\langle i \rangle}{d\ln x} = \sum_{i=0}^N i^2 p_i(x) - \langle i \rangle(x)^2 = \operatorname{Var}(i)(x).
$$

Strict positivity $\operatorname{Var}(i)(x) > 0$ holds because $p_0(x) > 0$, $p_N(x) > 0$, and $0 \neq N$, so the distribution cannot concentrate at a single point.

## Sources

- H. Abeliovich, "An empirical extremum principle for the Hill coefficient in ligand-protein interactions showing negative cooperativity", *Biophysical Journal* 89(1) (2005), 76–79, <https://doi.org/10.1529/biophysj.105.060194> (PMC1366580): section "Theory", Eqs. (3)–(4) (logarithmic derivative of mean binding number equals $\langle n^2 \rangle - \langle n \rangle^2$).
- D. Sigg, "A linkage analysis toolkit for studying allosteric networks in ion channels", *Journal of General Physiology* 141(1) (2013), 29–60, <https://doi.org/10.1085/jgp.201210859> (PMC3536525): section "Thermodynamics", Eqs. (4), (7)–(8) (partition-function derivatives).
