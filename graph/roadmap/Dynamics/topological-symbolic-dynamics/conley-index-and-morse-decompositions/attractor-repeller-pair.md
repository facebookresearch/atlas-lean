# Attractor–repeller pair of an isolated invariant set

An attractor inside an isolated invariant set, together with the set of points that are not drawn to it, splits the isolated invariant set into its simplest Morse decomposition.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow and let $S \subseteq \mathbb{R}^n$ be an isolated invariant set of $\varphi$, with the notation of [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md). Write $\operatorname{cl} Y$ for the closure of $Y \subseteq \mathbb{R}^n$. The *omega-limit set* and the *alpha-limit set* of a set $K \subseteq \mathbb{R}^n$ are

$$\omega(K) = \bigcap_{t > 0} \operatorname{cl} \varphi([t,\infty),K), \qquad \alpha(K) = \bigcap_{t < 0} \operatorname{cl} \varphi((-\infty,t],K),$$

and $\omega(x) = \omega(\{x\})$, $\alpha(x) = \alpha(\{x\})$ for a point $x$.

A set $A \subseteq S$ is an *attractor in* $S$ if there is a neighborhood $U$ of $A$ in $\mathbb{R}^n$ with

$$\omega(U \cap S) = A.$$

The *dual repeller* of an attractor $A$ in $S$ is

$$R = \{x \in S : \omega(x) \cap A = \varnothing\},$$

and the pair $(A,R)$ is called an *attractor–repeller pair decomposition* of $S$.

The definition includes the degenerate case $A = \varnothing$: the empty set is a neighborhood of itself and $\omega(\varnothing) = \varnothing$, so $\varnothing$ is an attractor in $S$, and its dual repeller is all of $S$.

## Remarks

The source's claims beyond the statement above. Mischaikow (§3, p. 12) observes that both members of the pair are again isolated invariant sets: the attractor directly from its definition, and the dual repeller by an argument using that $\mathbb{R}^n$ is locally compact and the flow continuous. Moeckel (§1, p. 231) phrases the definition inside $S$: $A$ is compact and invariant, and $\omega(U) = A$ for some set $U \subseteq S$ that is a neighborhood of $A$ relative to $S$. He treats the pair as the most basic [Morse decomposition](morse-decomposition.md), in which the attractor is the lower Morse set and the dual repeller supplies the second, upper one.

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)

## Proof depends on

None.

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §3, pp. 11–12 (omega- and alpha-limit sets of a set, attractor in $S$, dual repeller, attractor–repeller pair decomposition), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §1, pp. 229 and 231 (forward and backward limit sets, attractor, repeller, dual repeller, attractor–repeller pair), <https://doi.org/10.1017/S0143385700009445>.
