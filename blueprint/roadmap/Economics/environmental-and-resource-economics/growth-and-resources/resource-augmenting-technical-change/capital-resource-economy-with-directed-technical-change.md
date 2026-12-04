# Capital–resource economy with directed technical change

In the model of Di Maria and Valente, final output is a CES aggregate of a capital-intensive good $\tilde K$ and a resource-intensive good $\tilde R$,

$$
Y = \Big(\gamma \tilde K^{\frac{\sigma-1}{\sigma}} + (1-\gamma) \tilde R^{\frac{\sigma-1}{\sigma}}\Big)^{\frac{\sigma}{\sigma-1}}, \qquad \gamma \in (0,1),\ 0 < \sigma < 1.
$$

These goods are produced competitively from $n$ capital-specific and $m$ resource-specific intermediate varieties, $\tilde K = \big(\int_0^n (y^K_j)^\beta dj\big)^{1/\beta}$ and $\tilde R = \big(\int_0^m (y^R_j)^\beta dj\big)^{1/\beta}$ with $\beta \in (0,1)$. Each variety is supplied by a patent-holding monopolist with a linear technology using one unit of capital $K$ (rental rate $r$) or of extracted resource $R$ (price $q$) per unit, so monopoly prices are $r/\beta$ and $q/\beta$. Extraction is costless from a finite stock $H$ with $\dot H = -R$ and $\int_0^\infty R\,dt \le H(0)$, and extracting firms maximize $\int_0^\infty q R\, e^{-\int_0^t r}\,dt$. Output is the numeraire, and the varieties $n$, $m$ change over time through research.

With $N = n^{(1-\beta)/\beta}$ and $M = m^{(1-\beta)/\beta}$, the production side of a competitive equilibrium satisfies

$$
Y = \Big(\gamma (NK)^{\frac{\sigma-1}{\sigma}} + (1-\gamma)(MR)^{\frac{\sigma-1}{\sigma}}\Big)^{\frac{\sigma}{\sigma-1}}, \qquad r = \beta N f_x(x), \qquad q = \beta M (1-\gamma) f(x)^{1/\sigma}, \qquad \frac{\dot q}{q} = r,
$$

where $x = NK/(MR)$ is the *augmented capital–resource ratio* and

$$
f(x) = Y/(MR) = \big(\gamma x^{\frac{\sigma-1}{\sigma}} + 1 - \gamma\big)^{\frac{\sigma}{\sigma-1}}.
$$

The last condition is the Hotelling rule. The rates $\dot N/N$ and $\dot M/M$ are the rates of capital-augmenting and resource-augmenting technical progress. A *balanced growth equilibrium* is a competitive equilibrium in which $Y$, $M$, $R$ and $x$ all grow at constant rates.

The source defines a balanced growth equilibrium as a competitive equilibrium in which all endogenous variables grow at finite constant rates; this page requires it only of $Y$, $M$, $R$ and $x$, the variables the source's proofs use. The source's production function allows any elasticity $\sigma$; this page restricts to $0 < \sigma < 1$, the case its results treat.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Di Maria and S. Valente, "Hicks meets Hotelling: the direction of technical change in capital–resource economies", *Environment and Development Economics* 13(6):691–717, 2008, <https://doi.org/10.1017/S1355770X08004567>; published version (institutional repository, labelled published version): Section 3, equations (3)–(20), and the definition of a balanced growth equilibrium before Proposition 1, printed p. 701.
