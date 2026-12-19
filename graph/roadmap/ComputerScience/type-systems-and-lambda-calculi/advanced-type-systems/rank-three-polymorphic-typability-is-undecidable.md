# Kfoury–Wells: rank-k System F typability is undecidable for every k ≥ 3

One rank above the decidable rank-2 fragment, polymorphic type inference becomes impossible. For each fixed k of at least three, no algorithm decides whether a pure lambda term has a Curry-style System F derivation all of whose sequents have rank at most k.

**Theorem (Kfoury and Wells, 1994).** Let $R(0)$ be the quantifier-free System F types, and let $R(k+1) ::= R(k) \mid R(k) \to R(k+1) \mid \forall \alpha.\, R(k+1)$. The rank of a sequent $x_1{:}\sigma_1, \dots, x_n{:}\sigma_n \vdash M : \tau$ is the rank of its type $\sigma_1 \to \cdots \to \sigma_n \to \tau$, so the assigned types have rank at most $k-1$ and the derived type has rank at most $k$. System $\Lambda_k$ is Curry-style System F (VAR, APP, ABS, INST, GEN) restricted to derivations in which every sequent has rank at most $k$. Then for every fixed $k \ge 3$ it is undecidable whether a given pure lambda term is typable in $\Lambda_k$.

## Expansion

This is Theorem 3.2 of the source, proved by reduction from a system with constants. Let $\tau_0 = \alpha$, $\tau_{j+1} = \tau_j \to \alpha$, $\varphi_{c,k} = \forall \alpha.\, (\alpha \to \tau_k)$ and $\varphi_{\varepsilon,k} = \forall \alpha.\, ((\alpha \to \alpha) \to \tau_{k-1})$. For $k = 3$, for example, $\varphi_{c,3} = \forall \alpha.\, (\alpha \to (((\alpha \to \alpha) \to \alpha) \to \alpha))$. System $\Lambda_k[C_k]$ is $\Lambda_k$ with two constants $c : \varphi_{c,k}$ and $\varepsilon : \varphi_{\varepsilon,k}$. Equivalently, $A \vdash M : \tau$ holds in $\Lambda_k[C_k]$ if and only if $A \cup \{c : \varphi_{c,k}, \varepsilon : \varphi_{\varepsilon,k}\} \vdash M : \tau$ holds in $\Lambda_k$. Kfoury and Tiuryn (1992, §5 and Theorem 30) proved typability in $\Lambda_k[C_k]$ undecidable for $k \ge 3$.

Lemma 3.1 of the source gives, for each $k \ge 3$, a one-hole context $H_k[\,]$ such that, for every type assignment $A$, $M$ is typable from $A$ in $\Lambda_k[C_k]$ if and only if $H_k[M]$ has some type $\sigma \in R(k)$ from $A$ in $\Lambda_k$. In every such typing, the context forces the variables $c$ and $\varepsilon$ to receive exactly the types $\varphi_{c,k}$ and $\varphi_{\varepsilon,k}$. The context $H_3$ is given explicitly (Figure 3), built with Wells's methods from the undecidability proof for full System F. The contexts $H_4, H_5, \dots$ are said to be built in a similar manner. The undecidability of $\Lambda_k[C_k]$ is cited, not reproved, and has no graph page; it is named here as the missing lemma.

Key unstated prerequisites needed before this node is ready for formalization:

- The rank hierarchy, the rank of a sequent and the systems $\Lambda_k$ and $\Lambda_k[C_k]$.
- Missing lemma: undecidability of typability in $\Lambda_k[C_k]$ for $k \ge 3$ (Kfoury–Tiuryn, Theorem 30).
- The contexts $H_k[\,]$, and Lemma 3.1 in both directions, including the inversion argument that fixes the types of $c$ and $\varepsilon$.

## Depends on

- [Curry-style System F](../system-f/curry-style-system-f/curry-style-system-f.md)
- [Kfoury–Wells: rank-2 System F typability is decidable](rank-two-polymorphic-typability-is-decidable.md)

## Proof depends on

- [Curry-style System F](../system-f/curry-style-system-f/curry-style-system-f.md)

## Sources

- A. J. Kfoury and J. B. Wells, "A direct algorithm for type inference in the rank-2 fragment of the second-order λ-calculus", *Proceedings of the 1994 ACM Conference on LISP and Functional Programming*, 196–207, [https://doi.org/10.1145/182409.182456](https://doi.org/10.1145/182409.182456) (§2: rank of types and sequents and the systems $\Lambda_k$; §3: the systems $\Lambda_k[C_k]$, Lemma 3.1, Figure 3 and Theorem 3.2).
