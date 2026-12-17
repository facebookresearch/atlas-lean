# Continuation of attractor–repeller pairs and Morse decompositions

When a flow is perturbed within a continuous family, an attractor–repeller pair decomposition, and more generally a Morse decomposition, of an isolated invariant set persists for all nearby parameter values, isolated by the same neighborhoods.

Let $\varphi_\lambda : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$, $\lambda \in [-1,1]$, be flows forming a continuous family, meaning that $(\lambda,t,x) \mapsto \varphi_\lambda(t,x)$ is continuous on $[-1,1] \times \mathbb{R} \times \mathbb{R}^n$. Let $N \subseteq \mathbb{R}^n$ be compact and put $S_\lambda = \mathrm{Inv}(N,\varphi_\lambda)$, with the notation of [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md). For $\lambda_0 \le \lambda_1$ in $[-1,1]$, the sets $S_{\lambda_0}$ and $S_{\lambda_1}$ are *related by continuation* if $N$ is an isolating neighborhood for $\varphi_\lambda$ for every $\lambda \in [\lambda_0,\lambda_1]$.

Assume $N$ is an isolating neighborhood for $\varphi_0$.

**Theorem.**

1. *(Attractor–repeller pairs continue.)* Let $(A_0,R_0)$ be an attractor–repeller pair decomposition of $S_0$ ([Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md)). Then there are $\lambda_1$ with $0 < \lambda_1 \le 1$ and compact sets $N_A, N_R \subseteq N$ with $A_0 = \mathrm{Inv}(N_A,\varphi_0)$ and $R_0 = \mathrm{Inv}(N_R,\varphi_0)$ such that for every $\lambda \in [-\lambda_1,\lambda_1]$ the sets $N$, $N_A$ and $N_R$ are isolating neighborhoods for $\varphi_\lambda$ and $(\mathrm{Inv}(N_A,\varphi_\lambda), \mathrm{Inv}(N_R,\varphi_\lambda))$ is an attractor–repeller pair decomposition of $S_\lambda$.
2. *(Morse decompositions continue.)* Let $\{M_0(p) : p \in P\}$ be a Morse decomposition of $S_0$ with admissible order $<$ ([Morse decomposition of an isolated invariant set](morse-decomposition.md)). Then there are $\lambda_1$ with $0 < \lambda_1 \le 1$ and compact sets $N_p \subseteq N$, $p \in P$, with $M_0(p) = \mathrm{Inv}(N_p,\varphi_0)$ such that for every $\lambda \in [-\lambda_1,\lambda_1]$ the sets $N$ and $N_p$ are isolating neighborhoods for $\varphi_\lambda$ and $\{\mathrm{Inv}(N_p,\varphi_\lambda) : p \in P\}$ is a Morse decomposition of $S_\lambda$ for which $<$ is admissible.

Part 2 is a statement about the labelled family $(\mathrm{Inv}(N_p,\varphi_\lambda))_{p \in P}$ with the original order $<$: this order stays admissible even when some continued Morse sets are empty or when the flow-defined order of the continued family is weaker than $<$. The unlabelled attractor filtration of the continued decomposition may have fewer distinct members, since attractors that differ at $\lambda = 0$ can coincide once a Morse set becomes empty.

## Remarks

The source's claims beyond the statement above. Mischaikow (§3, pp. 12–13) proves part 1 by applying the perturbation robustness of isolating neighborhoods to $N$ and to isolating neighborhoods of $A_0$ and $R_0$, and then arguing by contradiction from the continuity of the family; he stresses that continuation is a statement about isolating neighborhoods rather than about the structure of the invariant sets, and that a degenerate isolated fixed point typically continues to the empty set. Moeckel (§1, pp. 233–234) continues an ordered Morse decomposition by continuing each attractor of its finite [attractor filtration](attractor-filtration.md) and rebuilding the Morse sets from the continued filtration, which keeps the same order structure; his example on p. 234 shows a Morse set that becomes empty and a continued order that is no longer the flow-defined one.

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)
- [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md)
- [Morse decomposition of an isolated invariant set](morse-decomposition.md)

## Proof depends on

- [Robustness of isolating neighborhoods under perturbation](robustness-of-isolating-neighborhoods.md)
- [Attractor filtration of an ordered Morse decomposition](attractor-filtration.md)

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §3, pp. 12–13 (continuation of isolated invariant sets through a common isolating neighborhood, Theorem 5 with its proof, and Theorem 7), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §1, pp. 233–234 (continuation of attractors and of ordered Morse decompositions through their attractor filtrations), <https://doi.org/10.1017/S0143385700009445>.
