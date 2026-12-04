# Currents and infinitesimal rectangles

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object,
$M$ an object and $V$ an $R$-module. An **$n$-current** on $M$ (relative to $V$) is an $R$-linear map
$E^n(M,V)\to V$ from the object of $V$-valued $n$-forms on microcubes; the $n$-currents form a
subobject $E_n(M,V)\subseteq V^{E^n(M,V)}$, and the pairing is written $\int_\Gamma\omega:=\Gamma(\omega)$.
A map $f:M\to N$ sends a current $\Gamma$ on $M$ to the current $f_*\Gamma$ on $N$ with
$\int_{f_*\Gamma}\omega=\int_\Gamma f^*\omega$.

An **infinitesimal singular $n$-rectangle** is a pair $(\gamma,d)$ of an $n$-microcube
$\gamma:D^n\to M$ and $d=(d_1,\dots,d_n)\in D^n$; it defines the $n$-current $\langle\gamma,d\rangle$
with $\int_{\langle\gamma,d\rangle}\omega=d_1\cdots d_n\cdot\omega(\gamma)$. For $i=1,\dots,n$ and
$\alpha\in\{0,1\}$ its $(i,\alpha)$ **face** $F_{i,\alpha}\langle\gamma,d\rangle$ is the infinitesimal
$(n-1)$-rectangle given by the $(n-1)$-microcube
$(e_1,\dots,\widehat{e_i},\dots,e_n)\mapsto\gamma(e_1,\dots,\alpha\cdot d_i,\dots,e_n)$ and the
$(n-1)$-tuple $(d_1,\dots,\widehat{d_i},\dots,d_n)$, and its **boundary** is the $(n-1)$-current

$$
\partial\langle\gamma,d\rangle=\sum_{i=1}^n\sum_{\alpha=0,1}(-1)^{i+\alpha}F_{i,\alpha}\langle\gamma,d\rangle .
$$

## Depends on

- [Differential forms on microcubes](../classical-differential-forms/microcube-forms.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Definition 14.3, the covariant functoriality of currents, (14.6)–(14.9).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
