# The empirical content of a theory is axiomatized by its UNCAF axioms

*Setting.* A *language* $\mathcal L$ is a finite set of relation symbols $R$, each with an arity $n_R \ge 1$. An $\mathcal L$-*data set* $\mathcal D$ consists of a finite nonempty set $D$ and an $n_R$-ary relation $R^{\mathcal D} \subseteq D^{n_R}$ for each symbol $R$; an $\mathcal L$-*structure* $\mathcal M$ consists of a nonempty set $M$ and relations $R^{\mathcal M} \subseteq M^{n_R}$. A structure $\mathcal M$ *rationalizes* a data set $\mathcal D$ if $D \subseteq M$ and $R^{\mathcal D} \subseteq R^{\mathcal M}$ for every $R$. An isomorphism of structures is a bijection of domains preserving every relation. A *theory* is a class of structures closed under isomorphism; a data set is $T$-*rationalizable* if some structure in $T$ rationalizes it, and otherwise *falsifies* $T$. The *empirical content* $\mathrm{ec}(T)$ is the class of all structures that rationalize no data set falsifying $T$.

An *atomic formula* is $t_1 = t_2$, $t_1 \ne t_2$ or $R(t_1, \dots, t_{n_R})$ for variable symbols $t_i$ and a relation symbol $R$. A *UNCAF axiom* (universal negation of a conjunction of atomic formulae) is a sentence

$$\forall v_1 \cdots \forall v_n\, \neg(\varphi_1 \wedge \cdots \wedge \varphi_m)$$

with atomic formulae $\varphi_1, \dots, \varphi_m$ in the variables $v_1, \dots, v_n$. For a set $\Gamma$ of axioms, $\mathcal T(\Gamma)$ is the class of structures in which every axiom of $\Gamma$ is true; $\mathrm{uncaf}(T)$ is the set of UNCAF axioms true in every member of $T$.

**Theorem.** For every theory $T$, $\mathrm{ec}(T) = \mathcal T(\mathrm{uncaf}(T))$.

## Depends on

None beyond the definitions on this page.

## Sources

- C. P. Chambers, F. Echenique and E. Shmaya, "The axiomatic structure of empirical content", *American Economic Review* 104(8) (2014), 2303–2319, <https://doi.org/10.1257/aer.104.8.2303>, Section II (languages, data sets, structures, Definition 1 rationalization, isomorphisms, Definition 2 theories, Definition 3 empirical content) and Section III (atomic formulae, Definition 4 UNCAF axioms, Theorem 1).
