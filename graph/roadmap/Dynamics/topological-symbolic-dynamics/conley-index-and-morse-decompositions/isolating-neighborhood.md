# Isolating neighborhood and isolated invariant set

An isolating neighborhood is a compact set whose largest invariant subset lies in its interior; the invariant sets that arise this way are the objects that Conley index theory studies.

Let $n \ge 1$ and let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, that is, a continuous map with $\varphi(0,x) = x$ and $\varphi(s,\varphi(t,x)) = \varphi(s+t,x)$ for all $s, t \in \mathbb{R}$ and $x \in \mathbb{R}^n$. For $T \subseteq \mathbb{R}$ and $Y \subseteq \mathbb{R}^n$ write $\varphi(T,Y) = \{\varphi(t,y) : t \in T,\ y \in Y\}$ and $\varphi(T,x) = \varphi(T,\{x\})$. A set $S \subseteq \mathbb{R}^n$ is *invariant* if $\varphi(\mathbb{R},S) = S$.

For $N \subseteq \mathbb{R}^n$ the *invariant part* of $N$ is

$$\mathrm{Inv}(N,\varphi) = \{x \in N : \varphi(\mathbb{R},x) \subseteq N\},$$

the largest invariant subset of $N$. A compact set $N \subseteq \mathbb{R}^n$ is an *isolating neighborhood* for $\varphi$ if

$$\mathrm{Inv}(N,\varphi) \subseteq \operatorname{int} N,$$

where $\operatorname{int} N$ is the interior of $N$ in $\mathbb{R}^n$. A set $S \subseteq \mathbb{R}^n$ is an *isolated invariant set* if $S = \mathrm{Inv}(N,\varphi)$ for some isolating neighborhood $N$; such an $N$ is said to isolate $S$. The definition allows $S = \varnothing$: every compact set containing no complete orbit, for instance $N = \varnothing$, is an isolating neighborhood of the empty set.

The same words are used for a homeomorphism $f : \mathbb{R}^n \to \mathbb{R}^n$, with

$$\mathrm{Inv}(N,f) = \{x \in N : f^k(x) \in N \text{ for every } k \in \mathbb{Z}\}$$

in place of $\mathrm{Inv}(N,\varphi)$, where $f^k$ is the $k$-fold iterate of $f$ for $k \ge 0$ and of $f^{-1}$ for $k < 0$: a compact $N$ is an isolating neighborhood for $f$ if $\mathrm{Inv}(N,f) \subseteq \operatorname{int} N$, and $S$ is an isolated invariant set of $f$ if $S = \mathrm{Inv}(N,f)$ for such an $N$.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §2, pp. 10–11 (invariant sets, isolating neighborhoods for flows and homeomorphisms, isolated invariant sets) and §3, p. 13 (the empty set as an isolated invariant set), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §1, p. 233 (isolating neighbourhood and isolated invariant set for a local flow), <https://doi.org/10.1017/S0143385700009445>.
- M. Mrozek and P. Pilarczyk, "The Conley index and rigorous numerics of attracting periodic orbits", in *Variational and Topological Methods in the Study of Nonlinear Phenomena* (Pisa, 2000), Progress in Nonlinear Differential Equations and Their Applications 49, Birkhäuser, Boston (2002), 65–74, §3 (invariant part, isolating neighborhood and isolated invariant set for a homeomorphism of $\mathbb{R}^d$).
