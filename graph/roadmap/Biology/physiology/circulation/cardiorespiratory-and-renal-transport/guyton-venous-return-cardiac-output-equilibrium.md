# Guyton venous-return and cardiac-output equilibrium

Guyton's analysis: venous return falls linearly as right atrial pressure rises toward mean systemic filling pressure, cardiac output rises with it by the Frank-Starling mechanism, and the circulation operates at their unique intersection.

Let $P_{ms}>P_{\min}$ and $R_{vr}>0$, let venous return be $VR(P)=(P_{ms}-P)/R_{vr}$ for right atrial pressure $P\in[P_{\min},P_{ms}]$, and let cardiac output be $F(P)$ for a continuous strictly increasing function $F$ on $[P_{\min},P_{ms}]$ with $F(P_{\min})<VR(P_{\min})$ and $F(P_{ms})>0$.

**Theorem (Guyton, 1955).** Under the hypotheses above there is a unique $P^*\in(P_{\min},P_{ms})$ with

$$
F(P^*)=\frac{P_{ms}-P^*}{R_{vr}},
$$

and the equilibrium cardiac output $F(P^*)$ increases strictly with $P_{ms}$, decreases strictly with $R_{vr}$, and increases when $F$ is replaced by a pointwise larger increasing function.

## Depends on

- [Frank–Starling mechanism](../frank-starling-mechanism.md)

## Proof depends on

- [Cardiac output](../cardiac-output.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lumped circulation with mean systemic filling pressure and resistance to venous return
2. Venous return as a decreasing function of right atrial pressure and cardiac output as an increasing Frank-Starling function
3. Existence, uniqueness and comparative statics of the operating point

## Sources

- [A. C. Guyton, *Determination of cardiac output by equating venous return curves with cardiac response curves*, Physiol. Rev. 35 (1955), 123-129](https://doi.org/10.1152/physrev.1955.35.1.123)
