# Ważewski's principle

If the points of a set that eventually leave it are retracted along the flow onto the points that leave immediately, then a topological mismatch between the set and its immediate exit set forces some orbit to stay in the set forever.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, with the notation of [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md), and write $\operatorname{cl} W$ for the closure of $W$ in $\mathbb{R}^n$. For $W \subseteq \mathbb{R}^n$ put

$$W^0 = \{x \in W : \varphi(t,x) \notin W \text{ for some } t > 0\},$$

$$W^- = \{x \in W : \varphi([0,t),x) \not\subseteq W \text{ for every } t > 0\},$$

the points of $W$ that eventually leave $W$ and the points that leave it immediately; clearly $W^- \subseteq W^0$. The set $W$ is a *Ważewski set* if

1. whenever $x \in W$, $t \ge 0$ and $\varphi([0,t],x) \subseteq \operatorname{cl} W$, then $\varphi([0,t],x) \subseteq W$; and
2. $W^-$ is closed relative to $W^0$.

A subset $B$ of a topological space $Y$ is a *strong deformation retract* of $Y$ if there is a continuous $H : Y \times [0,1] \to Y$ with $H(y,0) = y$ and $H(y,1) \in B$ for all $y \in Y$, and $H(b,s) = b$ for all $b \in B$ and $s \in [0,1]$.

**Theorem (Ważewski).** Let $W \subseteq \mathbb{R}^n$ be a Ważewski set. Then $W^0$ is open relative to $W$, and $W^-$ is a strong deformation retract of $W^0$ (each with the subspace topology from $\mathbb{R}^n$).

**Corollary.** Let $N$ be an isolating neighborhood for $\varphi$ that is a Ważewski set. If $N^-$ is not a strong deformation retract of $N$, then $\mathrm{Inv}(N,\varphi) \neq \varnothing$.

The corollary follows from the theorem: if $N^-$ is not a strong deformation retract of $N$, then $N^0 \neq N$, so some $x \in N$ has $\varphi([0,\infty),x) \subseteq N$; since $N$ is compact, the omega-limit set of $x$ is a nonempty invariant subset of $N$.

## Remarks

The source's claims beyond the statement above. The retraction in the theorem is built by moving points along their flow lines until they reach $W^-$ (Mischaikow, §4, p. 14). Since the hypotheses say nothing about the topology of $W$ and little about the flow on it, the principle applies in situations where the Conley index gives no information; on the other hand, a conclusion drawn from it at one parameter value can fail at nearby ones (§4, p. 14); compare [the Ważewski property and continuation of the Conley index](wazewski-property-and-continuation.md).

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)

## Proof depends on

- [Attracted orbits have nonempty ω-limit sets](../../ergodic-theory/invariant-laws-and-extensions/nonempty-omega-limit-of-forall-eventuall.md)

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §4, pp. 13–14 (the sets $W^0$ and $W^-$, the two conditions defining a Ważewski set, Theorem 8, and the consequence for isolating neighborhoods), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
