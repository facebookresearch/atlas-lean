# Robustness of isolating neighborhoods under perturbation

An isolating neighborhood of a flow stays isolating for every nearby flow, and an isolating neighborhood of a homeomorphism stays isolating for every nearby homeomorphism and for every continuous selector of a small multivalued enclosure of the map; this is what lets a numerically computed enclosure certify isolation for the true system.

Let $n \ge 1$ and write $\|\cdot\|$ for the Euclidean norm on $\mathbb{R}^n$; isolating neighborhoods are as in [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md).

**Theorem (flows).** Let $\varphi$ be a flow on $\mathbb{R}^n$ and let $N$ be an isolating neighborhood for $\varphi$.

1. There is a neighborhood $\mathcal{W}$ of $\varphi$ in the space of continuous maps $\mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ with the compact-open topology such that $N$ is an isolating neighborhood for every flow $\psi \in \mathcal{W}$.
2. In particular, let $\varphi_\lambda$, $\lambda \in [-1,1]$, be flows on $\mathbb{R}^n$ such that $(\lambda,t,x) \mapsto \varphi_\lambda(t,x)$ is continuous and $\varphi_0 = \varphi$. Then there is $\lambda_S$ with $0 < \lambda_S \le 1$ such that $N$ is an isolating neighborhood for $\varphi_\lambda$ for every $\lambda \in [-\lambda_S,\lambda_S]$.

For the rest of the page let $f : \mathbb{R}^n \to \mathbb{R}^n$ be a homeomorphism and let $N \subseteq \mathbb{R}^n$ be an isolating neighborhood for $f$.

For $\varepsilon > 0$ let $F_\varepsilon$ be the multivalued map that sends $x \in \mathbb{R}^n$ to the closed ball

$$F_\varepsilon(x) = \{y \in \mathbb{R}^n : \|y - f(x)\| \le \varepsilon\}.$$

A *trajectory* of $F_\varepsilon$ is a sequence $(x_k)_{k \in \mathbb{Z}}$ in $\mathbb{R}^n$ with $x_{k+1} \in F_\varepsilon(x_k)$ for every $k \in \mathbb{Z}$, and $\mathrm{Inv}(N,F_\varepsilon)$ is the set of points $x_0$ of trajectories $(x_k)_{k \in \mathbb{Z}}$ of $F_\varepsilon$ with $x_k \in N$ for all $k$. The set $N$ is an *isolating neighborhood for* $F_\varepsilon$ if

$$\{y \in \mathbb{R}^n : \|y - x\| \le \varepsilon \text{ for some } x \in \mathrm{Inv}(N,F_\varepsilon)\} \subseteq \operatorname{int} N.$$

A *continuous selector* of $F_\varepsilon$ is a continuous map $g : \mathbb{R}^n \to \mathbb{R}^n$ with $g(x) \in F_\varepsilon(x)$ for every $x$. For such a $g$, $\mathrm{Inv}(N,g)$ is the set of points $x_0$ of sequences $(x_k)_{k \in \mathbb{Z}}$ in $N$ with $x_{k+1} = g(x_k)$ for all $k$ (for a homeomorphism $g$ this is the set $\{x \in N : g^k(x) \in N \text{ for all } k \in \mathbb{Z}\}$), and $N$ is an isolating neighborhood for $g$ if $\mathrm{Inv}(N,g) \subseteq \operatorname{int} N$.

**Theorem (homeomorphisms).**

1. There is $\varepsilon > 0$ such that $N$ is an isolating neighborhood for every homeomorphism $g : \mathbb{R}^n \to \mathbb{R}^n$ with $\|f(x) - g(x)\| < \varepsilon$ for all $x \in \mathbb{R}^n$.
2. There is $\varepsilon > 0$ such that $N$ is an isolating neighborhood for the multivalued map $F_\varepsilon$.
3. For every $\varepsilon > 0$: if $N$ is an isolating neighborhood for $F_\varepsilon$, then $N$ is an isolating neighborhood for every continuous selector $g$ of $F_\varepsilon$.

## Remarks

The source's claims beyond the statement above. Moeckel (§1, p. 233) explains the flow theorem: the isolating condition says that every boundary point of $N$ leaves $N$ in forward or backward time, and since $N$ and its boundary are compact this persists under perturbations that are small in the compact-open topology. Mischaikow (§2, p. 11) states that the homeomorphism result has an analogue for flows, uses it in §3 (p. 12) in the form of part 2 of the flow theorem, and presents part 2 of the homeomorphism theorem as a restatement of part 1 in the language of multivalued maps. In §6 (pp. 16–17) he explains that part 3 is what turns a numerical computation with error bound $\varepsilon$ into rigorous information: the true map is a continuous selector of the $\varepsilon$-enclosure, so an isolating neighborhood found for the enclosure isolates an invariant set of the true map.

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)

## Proof depends on

None.

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §2, p. 11, Propositions 1, 2 and 3 (with the remark that a similar result holds for flows), §3, p. 12 (the flow version applied to a continuous family in the proof of Theorem 5), and §6, pp. 16–17, <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §1, p. 233 (isolating neighbourhoods persist under perturbations of the local flow that are small in the compact-open topology), <https://doi.org/10.1017/S0143385700009445>.
