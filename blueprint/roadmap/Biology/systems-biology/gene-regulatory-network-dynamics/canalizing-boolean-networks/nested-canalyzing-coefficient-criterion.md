# Nested canalyzing coefficient criterion

This page asks how to recognise a Boolean function that is nested canalyzing with respect to a fixed order of its variables from its polynomial coefficients over $\mathbb{F}_2$. It also asks which set of coefficient vectors these functions form.

**Setting.** Boolean functions $h : \mathbb{F}_2^n \to \mathbb{F}_2$ are identified with square-free polynomials $h = \sum_{S \subseteq [n]} c_S\prod_{i\in S}x_i$ in $R = \mathbb{F}_2[x_1,\dots,x_n]/\langle x_i^2 - x_i\rangle$, where $[n] = \{1,\dots,n\}$, i.e. with coefficient vectors $(c_S) \in \mathbb{F}_2^{2^n}$. $h$ is *nested canalyzing* (NCF) with respect to a permutation $\sigma$ of $[n]$, canalyzing inputs $a_i \in \mathbb{F}_2$ and canalyzed outputs $b_i \in \mathbb{F}_2$ if $h = b_1$ when $x_{\sigma(1)} = a_1$; otherwise $h = b_2$ when $x_{\sigma(2)} = a_2$; ...; otherwise $h = b_n$ when $x_{\sigma(n)} = a_n$, and $h = \bar b_n$ (where $\bar b_n = 1 + b_n$) if no variable takes its canalyzing value. $h$ is nested canalyzing if it is nested canalyzing with respect to some permutation, inputs and outputs. The permutation $\sigma$ orders $[n]$ by $\sigma(i) <_\sigma \sigma(j)$ if and only if $i < j$. For $S \ne \emptyset$ let $r_S^\sigma$ be the $\sigma$-largest element of $S$ (its largest element for $<_\sigma$) and $[r_S^\sigma] = \{\sigma(1), \dots, r_S^\sigma\}$ its completion, the elements of $[n]$ that are not $\sigma$-larger than $r_S^\sigma$. $\bar{\mathbb{F}}_2$ is the algebraic closure of $\mathbb{F}_2$, and the ideal $\mathbb{I}(V)$ of a set $V \subseteq \mathbb{F}_2^{2^n}$ is the set of polynomials in $\bar{\mathbb{F}}_2[c_S : S \subseteq [n]]$ that vanish at every point of $V$.

**Theorem (coefficient characterisation).** $h$ is nested canalyzing with respect to $\sigma$ (for some inputs and outputs) if and only if $c_{[n]} = 1$ and, for every nonempty proper subset $S \subsetneq [n]$ (the source prints "any proper subset", but $r_\emptyset^\sigma$ is undefined, and $c_\emptyset$ is unconstrained since adding $1$ to a nested canalyzing function flips every $b_i$),

$$c_S = c_{[r_S^\sigma]}\prod_{\sigma(i) \in [r_S^\sigma]\setminus S} c_{[n]\setminus\{\sigma(i)\}}.$$

Hence the NCFs with respect to $\sigma$ form the variety $V_\sigma^{\mathrm{ncf}} \subset \mathbb{F}_2^{2^n}$ cut out by these binomial-type equations, and all NCFs form $V^{\mathrm{ncf}} = \bigcup_\sigma V_\sigma^{\mathrm{ncf}}$, with ideal $\mathbb{I}(V^{\mathrm{ncf}})$.

## Proof sketch

Writing an NCF as nested products $h = \bar b_n + \prod(x_{\sigma(1)} - a_1)\cdots$ and expanding shows that the top coefficient $c_{[n]} = 1$ and each lower coefficient factors through the coefficients $c_{[n]\setminus\{\sigma(i)\}}$, which encode the canalyzing input values, and the prefix coefficients $c_{[r_S^\sigma]}$, which encode the outputs; conversely such factorisations reassemble into the nested form.

## Sources

- Franziska Hinkelmann and Abdul Salam Jarrah, "Inferring Biologically Relevant Models: Nested Canalyzing Functions", *ISRN Biomathematics* 2012 (2012), 1–7, <https://doi.org/10.5402/2012/613174>. Preprint version: arXiv:1011.6064 (2010), Section 2, Theorem 2.4 and Corollary 2.5, <https://doi.org/10.48550/arXiv.1011.6064>.
