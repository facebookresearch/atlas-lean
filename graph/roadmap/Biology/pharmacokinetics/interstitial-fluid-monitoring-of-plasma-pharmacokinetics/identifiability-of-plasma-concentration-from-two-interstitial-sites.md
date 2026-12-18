# Identifiability of the plasma concentration profile from two interstitial-fluid sites

Let a plasma profile be a function $C_P$ of time $t \in \mathbb{R}$ that vanishes for $t < 0$ and is continuous for $t \ge 0$ (a jump at $t = 0$, as after an intravenous bolus, is allowed). For a rate constant $k$, the interstitial-fluid (ISF) profile of a site exchanging passively with plasma at rate $k$ from a drug-free start is the [effect-compartment concentration](../pharmacodynamic-response-models/effect-conc.md) with initial value $0$,

$$C(t) = \int_0^t e^{-k(t-s)}\,k\,C_P(s)\,ds .$$

The parameters are called uniquely identifiable from an output if any two distinct parameter values give distinct outputs.

1. $C$ vanishes for $t \le 0$, is continuous, and has derivative $C'(t) = k\,(C_P(t) - C(t))$ at every $t > 0$. Every function $D$ that is continuous for $t \ge 0$, has $D(0) = 0$ and has derivative $k\,(C_P(t) - D(t))$ at every $t > 0$ outside a countable set equals $C$ for $t \ge 0$.
2. One site: for $k, \bar k > 0$, the profile $\bar C_P = \frac{k}{\bar k} C_P + \big(1 - \frac{k}{\bar k}\big) C$, which is $C + C'/\bar k$ for $t > 0$, is a plasma profile whose ISF profile at rate $\bar k$ is $C$, and it is nonnegative when $C_P$ is and $k \le \bar k$. So the pair $(k, C_P)$, with $k > 0$, is not uniquely identifiable from the ISF profile of one site, even among the nonnegative plasma profiles whose ISF profile is not zero.
3. Two sites: let $C_1$ and $C_2$ be the ISF profiles at rates $k_1$ and $k_2$, so that

    $$\frac{dC_1}{dt} = k_1\,\big(C_P(t) - C_1(t)\big), \qquad \frac{dC_2}{dt} = k_2\,\big(C_P(t) - C_2(t)\big) \qquad (t > 0).$$

    Among the parameter values $(k_1, k_2, C_P)$ with $k_1, k_2 > 0$, $k_1 \ne k_2$ and $C_1 \not\equiv C_2$, the parameters are uniquely identifiable from the ordered pair $(C_1, C_2)$: two such values that give the same pair coincide.
4. $C_P = 0$ gives $C = 0$ at every rate, so $C_1 = C_2 = 0$ for every pair of rates; and for $k_1, k_2 > 0$ with $k_1 \ne k_2$, the profiles differ, $C_1 \not\equiv C_2$, exactly when $C_P \not\equiv 0$.

## Related topics

- [Plasma identifiability for right-derivative site solutions](plasma-identifiability-two-site.md)

## Sources

- M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, Methods of estimating plasma pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial fluid drug concentrations, Clin. Transl. Sci. 18 (2025), e70248, Definition 2, Theorem 2 and Eq. (2). <https://doi.org/10.1111/cts.70248> (PMCID: PMC12224287)
