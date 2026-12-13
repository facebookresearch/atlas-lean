# Fixed points of the collective growth map

**Within-collective ecology.** Two particle types (red $0$, blue $1$) grow inside a collective according to the competitive [Lotka–Volterra system](../../replicator-and-lotka-volterra-equivalence/lv-field.md)

$$\frac{dN_0}{dt} = r_0 N_0\big(1 - a_{00}N_0 - a_{01}N_1\big), \qquad \frac{dN_1}{dt} = r_1 N_1\big(1 - a_{10}N_0 - a_{11}N_1\big),$$

with maximal growth rates $r_0 > r_1 > 0$ and competition coefficients $a_{ij} \ge 0$ (carrying-capacity scale set to $1$). Write $N = N_0 + N_1$ and colour $x = N_0/N$.

**Growth map.** A collective is founded with $B$ particles of colour $\phi \in [0,1]$ and grows for a time $T$; the [growth map](../growth-map.md) $G(\phi) = G(\phi, T, B)$ is the colour $x(T)$ of the solution with $N_0(0) = B\phi$ and $N_1(0) = B(1 - \phi)$. A fixed point $p$ of $G$ is called *stable* when it is [locally attracting relative to $[0,1]$](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-locally-attracting-on.md) (the iterates of $G$ from every colour in $[0,1]$ close enough to $p$ tend to $p$), and *unstable* when it is not; this is not Lyapunov stability.

**Proposition.**

1. *Solutions.* For $B > 0$ and $\phi \in [0,1]$, there is a real-time function starting at $(B\phi, B(1-\phi))$ that satisfies the system for every $t \ge 0$, with an ordinary derivative at $0$, every such function starting at that point agrees with it on $[0,\infty)$, and $N(t) > 0$ for $t \ge 0$.
2. *Fixed points.* For $T, B > 0$: $G(0) = 0$ and $G(1) = 1$, $G$ is continuous on $[0,1]$ and maps $(0,1)$ into itself, and if $0$ and $1$ are both stable or both unstable, then $G$ has a fixed point in $(0,1)$.
3. *Quasi-exponential growth.* For $T, B > 0$ and $m \ge a_{ij}$ for all $i, j$ with $B\,m\,e^{r_0T} < 1 - r_1/r_0$: $\phi < G(\phi)$ for every $\phi \in (0,1)$, so $G$ has no fixed point in $(0,1)$, $1$ is stable and $0$ is unstable. In particular there are $T_0 > 0$ and $c > 0$ such that this holds whenever $0 < T < T_0$, $B > 0$, $m \ge a_{ij}$ for all $i, j$ and $B\,m < c$.
4. *Saturating growth with coexistence.* If $a_{01} < a_{11}$ and $a_{10} < a_{00}$, then for $B > 0$ and every $\phi \in (0,1)$,

    $$G(\phi, T, B) \to x^* = \frac{a_{11} - a_{01}}{(a_{00} + a_{11}) - (a_{10} + a_{01})} \qquad (T \to \infty);$$

    hence for every $\varepsilon > 0$ and all large $T$, $G$ has a fixed point in $(0,1)$ within $\varepsilon$ of $x^*$.

## Sources

- G. Doulcier, A. Lambert, S. De Monte, P. B. Rainey, "Eco-evolutionary dynamics of nested Darwinian populations and the emergence of community-level heredity", eLife 9 (2020) e53433, Results (Figure 5, growth function) and Appendix 2 (competitive Lotka–Volterra model, Equation 1; growth function, Definition 2; Propositions 1–4 with proofs; Appendix 2—figure 3), <https://doi.org/10.7554/eLife.53433> (PMC7440921). The source states item 3 for $T$ close to $0$ and $B\,a_{\max} \ll 1$ (Proposition 2), and in Proposition 3 that as $T \to \infty$ the fixed points of the growth function and their stability correspond to the equilibria of its Equation 1; item 1, the map of $(0,1)$ into itself in item 2, the explicit condition and constants of item 3, and item 4 (the coexistence case of Proposition 3) are derived here.
