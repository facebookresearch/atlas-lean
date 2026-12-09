# Mapping telescope of a periodic self-map

For a prime $p$, height $n \ge 1$, a finite $p$-local spectrum $F$ of chromatic type $n$, and a $v_n$-self-map $v \colon \Sigma^d F \to F$ ($d > 0$), the mapping telescope $v^{-1} F$ is the sequential homotopy colimit $F \to \Sigma^{-d} F \to \Sigma^{-2d} F \to \cdots$ obtained by inverting $v$. At height $0$, $T(0) = \mathbb{S}_{(p)}[p^{-1}] \simeq H\mathbb{Q}$.

Fix a prime $p$.

1. For height $n \ge 1$, let $F$ be a finite $p$-local spectrum of chromatic type $n$ (so $K(m)_* F = 0$ for $0 \le m < n$ and $K(n)_* F \neq 0$), and let $v \colon \Sigma^d F \to F$ be a $v_n$-self-map of positive degree $d > 0$ (whose existence is guaranteed by the periodicity theorem). The **mapping telescope** of $v$ on $F$ is the sequential colimit in $\mathrm{Sp}$

$$
v^{-1} F = \operatorname{hocolim}\Bigl(F \xrightarrow{\;\Sigma^{-d} v\;} \Sigma^{-d} F \xrightarrow{\;\Sigma^{-2d} v\;} \Sigma^{-2d} F \longrightarrow \cdots\Bigr).
$$

Its homotopy groups satisfy $\pi_*(v^{-1} F) \cong v^{-1} \pi_*(F)$, which are $d$-periodic, and its Morava $K$-homology satisfies $K(n)_*(v^{-1} F) \cong K(n)_*(F) \neq 0$ while $K(m)_*(v^{-1} F) = 0$ for every $m \neq n$ (since $K(m)_*(v)$ is nilpotent for $m \neq n$).
2. At height $n = 0$, taking $F = \mathbb{S}_{(p)}$ and the degree-zero self-map $v_0 = p \cdot \mathrm{id}$ yields the rational sphere spectrum $T(0) = p^{-1} \mathbb{S}_{(p)} \simeq H\mathbb{Q}$.

## Depends on

- [Chromatic type](../chromatic-type.md)
- [Periodic self-map at a chromatic height](../vn-self-map.md)
- [The periodicity theorem](../periodicity-theorem.md)
- [Finite spectra of every chromatic type](../finite-spectrum-of-each-chromatic-type.md)

## Proof depends on

- [Periodic self-map at a chromatic height](../vn-self-map.md)
- [The periodicity theorem](../periodicity-theorem.md)
- [Finite spectra of every chromatic type](../finite-spectrum-of-each-chromatic-type.md)

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://doi.org/10.1515/9781400882489), Annals of Mathematics Studies **128**, Princeton University Press, 1992, Chapter 7, Section 7.5.
- M. J. Hopkins and J. H. Smith, [“Nilpotence and stable homotopy theory II”](https://doi.org/10.2307/120991), *Annals of Mathematics* **148** (1998), 1–49, Section 1.
