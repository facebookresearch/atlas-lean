# Ideal of nested canalyzing models fitting data

This page asks how to describe, by polynomial ideals, all the nested canalyzing rules for one network node that agree with given input–output data. The aim is to restrict the large space of data-consistent Boolean models to the nested canalyzing ones.

**Setting.** Boolean functions $h : \mathbb{F}_2^n \to \mathbb{F}_2$ are identified with square-free polynomials $h = \sum_{S \subseteq [n]} c_S\prod_{i\in S}x_i$ in $R = \mathbb{F}_2[x_1,\dots,x_n]/\langle x_i^2 - x_i\rangle$, where $[n] = \{1,\dots,n\}$, i.e. with coefficient vectors $(c_S) \in \mathbb{F}_2^{2^n}$. $h$ is *nested canalyzing* (NCF) with respect to a permutation $\sigma$ of $[n]$, canalyzing inputs $a_i \in \mathbb{F}_2$ and canalyzed outputs $b_i \in \mathbb{F}_2$ if $h = b_1$ when $x_{\sigma(1)} = a_1$; otherwise $h = b_2$ when $x_{\sigma(2)} = a_2$; ...; otherwise $h = b_n$ when $x_{\sigma(n)} = a_n$, and $h = \bar b_n$ (where $\bar b_n = 1 + b_n$) if no variable takes its canalyzing value. $V_\sigma^{\mathrm{ncf}} \subset \mathbb{F}_2^{2^n}$ is the set of coefficient vectors of the NCFs with respect to $\sigma$, and $V^{\mathrm{ncf}} = \bigcup_\sigma V_\sigma^{\mathrm{ncf}}$ is the set of coefficient vectors of all NCFs. $\bar{\mathbb{F}}_2$ is the algebraic closure of $\mathbb{F}_2$, $\bar{\mathbb{F}}_2[c_S]$ and $\bar{\mathbb{F}}_2[b_H]$ are the polynomial rings over it in the variables $c_S$ and $b_H$ for $S, H \subseteq [n]$, and $\mathbb{I}(V^{\mathrm{ncf}})$ is the ideal of the polynomials in $\bar{\mathbb{F}}_2[c_S]$ that vanish at every point of $V^{\mathrm{ncf}}$. The data are input states $\mathbf{s}_j \in \mathbb{F}_2^n$, with coordinates $s_{j,e}$ for $e = 1, \dots, n$, and the node's observed outputs $t_j \in \mathbb{F}_2$. A polynomial $h \in R$ fits the data, and is a model, if $h(\mathbf{s}_j) = t_j$ for every $j$. The $\mathbb{F}_2$-rational points of an ideal are the common zeros of its polynomials whose coordinates all lie in $\mathbb{F}_2$.

**Theorem (models fitting data).** Let $D = \{(\mathbf{s}_j, t_j)\}_{j=1}^r$ be input–output data for one network node, $f$ any interpolating polynomial and $I = \langle\prod_{j}(1 - \prod_e(1 - (x_e - s_{j,e})))\rangle$ the ideal of functions vanishing on the inputs, so the set of all models fitting $D$ is $f + I$. Writing each model as $f + g\cdot p$, with $p = \prod_{j}\big(1 - \prod_e(1 - (x_e - s_{j,e}))\big)$ the generator of $I$ and $g = \sum_H b_H\prod_{i\in H}x_i$, and collecting coefficients $c_S = W_S(b_H, \mathbf{s}_j, t_j)$, the kernel of the ring map $\Phi : \bar{\mathbb{F}}_2[c_S] \to \bar{\mathbb{F}}_2[b_H]$, $c_S \mapsto W_S$, is the ideal of all polynomials fitting $D$, and the ideal of all nested canalyzing functions fitting $D$ is

$$\mathbb{I}(V^{\mathrm{ncf}}) + \ker\Phi.$$

Its $\mathbb{F}_2$-rational points (computable by Gröbner bases) are exactly the NCF models consistent with the data.

## Proof sketch

Intersecting the elimination-theoretic description of all data-consistent polynomials with the NCF variety restricts the huge model space $f + I$ to biologically motivated regulatory rules, since nested canalyzing rules are stable and common in gene regulatory networks.

## Sources

- Franziska Hinkelmann and Abdul Salam Jarrah, "Inferring Biologically Relevant Models: Nested Canalyzing Functions", *ISRN Biomathematics* 2012 (2012), 1–7, <https://doi.org/10.5402/2012/613174>. Preprint version: arXiv:1011.6064 (2010), Section 3, Theorem 3.1 and Corollary 3.2, <https://doi.org/10.48550/arXiv.1011.6064>.
