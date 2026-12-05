# Infinitesimal singular rectangles and their boundary

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object and
$D\subseteq R$ its first-order infinitesimals.
Let $M$ be an object and $V$ an $R$-module. An **infinitesimal singular $n$-rectangle** on $M$ is a
pair $(\gamma,d)$ of an $n$-microcube $\gamma:D^n\to M$ and $d=(d_1,\dots,d_n)\in D^n$; it defines the
$n$-current $\langle\gamma,d\rangle$ with $\int_{\langle\gamma,d\rangle}\omega=d_1\cdots d_n\cdot\omega(\gamma)$.
For $i=1,\dots,n$ and $\alpha\in\{0,1\}$ its $(i,\alpha)$ **face** $F_{i,\alpha}\langle\gamma,d\rangle$ is the
infinitesimal singular $(n-1)$-rectangle given by the $(n-1)$-microcube
$(e_1,\dots,\widehat{e_i},\dots,e_n)\mapsto\gamma(e_1,\dots,\alpha\cdot d_i,\dots,e_n)$ and the
$(n-1)$-tuple $(d_1,\dots,\widehat{d_i},\dots,d_n)$, and its **boundary** is the $(n-1)$-current

$$
\partial\langle\gamma,d\rangle=\sum_{i=1}^n\sum_{\alpha=0,1}(-1)^{i+\alpha}F_{i,\alpha}\langle\gamma,d\rangle .
$$

## Depends on

- [Currents](currents.md)
- [Differential forms on microcubes](../classical-differential-forms/microcube-forms.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, (14.6)–(14.9). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
