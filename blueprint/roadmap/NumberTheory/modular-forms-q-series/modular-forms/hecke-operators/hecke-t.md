# Hecke operators $T_n$ (Shimura's in weight 2, for a group of level $N$)

Let $N \geq 1$,
$\Gamma$ a subgroup of $\mathrm{SL}_2(\mathbb{Z})$ containing $\Gamma_1(N)$ (a group of level $N$
when moreover $\Gamma \subseteq \Gamma_0(N)$), and $n \geq 1$. Let $q$ = `primeToPart N n` be the
largest divisor of $n$ prime to $N$ (`primeToPart_dvd`, `coprime_primeToPart`, `dvd_primeToPart`)
and $m$ = `levelPart N n` $= n / q$. On cusp forms of weight $k$ for $\Gamma$,

$$T_n = T_m T_q, \qquad f \mid T_n = (f \mid T_m) \mid T_q,$$

with $T_m = [\Gamma \alpha \Gamma]_k$, $\alpha = \begin{pmatrix} 1 & 0 \\ 0 & m \end{pmatrix}$
(`heckeTm`), and
$T_q$ the sum of the $[\Gamma \beta \Gamma]_k$ over the double cosets of the integral $\beta$ with
$\det \beta = q$, $\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$ (`heckeTq`).
When moreover $\Gamma \subseteq \Gamma_0(N)$, for $k = 2$ these are Shimura's operators $T_n$
on $S_2(\Gamma)$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc. Japan 25 (1973), 523–544, §1, p. 525 (the definition of $T_n = T_m T_q$).
