# BPA simulation as structural subtyping

Fix a finite guarded BPA specification in Greibach normal form, with equation $X\triangleq\sum_{\ell\in L_X}\ell\cdot p_{X,\ell}$ for each process variable $X$. Choose a fresh label $\mathsf{end}$ outside all its action sets, and let $t_0$ be any closed named type over a separate type signature. Use fresh constructor names $t$ and $t_X$, one $t_X$ for each process variable. For a process word $p$ and a named continuation type $\tau$, define $p\mathbin{\#}\tau$ by recursion on the finite word:

$$
\varepsilon\mathbin{\#}\tau=\tau,
\qquad
(X\cdot p)\mathbin{\#}\tau=t_X[p\mathbin{\#}\tau].
$$

Extend the signature by the nullary constructor $t\triangleq\mathsf{N}\{\mathsf{end}:t_0\}$ and, for each $X$, the unary constructor $t_X$ with formal parameter $\alpha$ and body

$$
t_X[\alpha]\triangleq\mathsf{N}\bigl(\{\ell:p_{X,\ell}\mathbin{\#}\alpha\}_{\ell\in L_X}\cup\{\mathsf{end}:t_0\}\bigr).
$$

The union combines two disjoint sets of fields. Every added body is nonempty. One may take $t_0\triangleq\mathsf{N}\{\mathsf{end}:t_0\}$ so that all defining bodies in the resulting signature are nonempty records.

**Theorem (DeYoung, Mordido, Pfenning and Das, Theorem 2.3).** Write $E(p)=p\mathbin{\#}t$ for the closed named type encoding $p$. For every pair of process words $p,q$ over the specification,

$$
p\lesssim q\quad\Longleftrightarrow\quad E(q)\leq E(p).
$$

## Depends on

- [Guarded BPA simulation in Greibach normal form](guarded-bpa-simulation.md)
- [Coinductive structural subtyping for type constructors](coinductive-structural-subtyping-for-type-constructors.md)

## Proof depends on

No additional prerequisites beyond the two definitions above.

## Proof sketch

Induction on the word $r$ gives $(r\odot s)\mathbin{\#}\tau=r\mathbin{\#}(s\mathbin{\#}\tau)$ for every process word $s$ and named continuation $\tau$. Thus unfolding $E(p)$ gives the end field of type $t_0$ and, for each transition $p\xrightarrow{a}p'$, a field $a$ of type $E(p')$. If $p=\varepsilon$, only the end field remains. The end fields of two encodings compare by reflexivity, which follows by coinduction on identical types.

If $p\lesssim q$, every action field of $E(p)$ has a matching field of $E(q)$, and their successor processes are again related by simulation. These pairs and their unfoldings satisfy the record subtyping rules: width requires the fields of the right-hand record, and depth requires the comparisons of the successor encodings in the same order. Coinduction yields $E(q)\leq E(p)$.

Conversely, consider the relation consisting of all pairs $(p,q)$ with $E(q)\leq E(p)$. Inverting unfolding and the record rule, every transition of $p$ has a matching transition of $q$, and their successors again belong to this relation by the depth premises. Therefore the relation is a simulation, and it is contained in $\lesssim$.

## Remarks

With empty records allowed, one can omit the end field from every $t_X$ and use $t\triangleq\mathsf{N}\{\}$ instead (Theorem 2.1). With variant records, replace $\mathsf{N}$ by $+$ throughout, taking $t_0\triangleq+\{\mathsf{end}:t_0\}$ for a variant-only signature. The same reasoning then gives $p\lesssim q$ if and only if $E(p)\leq E(q)$, since the variant rule requires the fields of the left-hand type.

## Sources

- Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>; [arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.3.2, p. 10, the continuation encoding, Theorems 2.1 and 2.3, and the variant-record remark following Corollary 2.4.
