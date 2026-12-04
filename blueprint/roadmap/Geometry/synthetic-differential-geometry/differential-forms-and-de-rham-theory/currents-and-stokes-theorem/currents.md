# Currents

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object and
$D\subseteq R$ its first-order infinitesimals.
Let $M$ be an object and $V$ an $R$-module. An **$n$-current** on $M$ (relative to $V$) is an
$R$-linear map $E^n(M,V)\to V$ from the object of $V$-valued $n$-forms on microcubes; the $n$-currents
form a subobject $E_n(M,V)\subseteq V^{E^n(M,V)}$, and the pairing is written
$\int_\Gamma\omega:=\Gamma(\omega)$. A map $f:M\to N$ pulls forms back by $(f^*\omega)(\gamma)=\omega(f\circ\gamma)$
and sends a current $\Gamma$ on $M$ to the current $f_*\Gamma$ on $N$ with
$\int_{f_*\Gamma}\omega=\int_\Gamma f^*\omega$.

## Depends on

- [Differential forms on microcubes](../classical-differential-forms/microcube-forms.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Definition 14.3 and the covariant functoriality of currents. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
