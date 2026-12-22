# Moment convergence of the number of blocks of a Λ-coalescent to the speed function

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) < \Lambda([0, 1])$ such that the
Λ-coalescent comes down from infinity, and let $N_t$ and $v$ be as in
[the almost sure asymptotics of the number of blocks](the-number-of-blocks-of-a-coalescent-is-asymptot.md). Then for every $d \in [1, \infty)$,

$$\lim_{s \downarrow 0} \mathbb E\Bigl[\,\sup_{0 < t \le s} \Bigl|\frac{N_t}{v(t)} - 1\Bigr|^d\,\Bigr] = 0 .$$

The case $d = 1$ already implies the almost sure statement: $X_s = \sup_{0 < t \le s} |N_t / v(t) - 1|$
decreases as $s \downarrow 0$, and by Fatou's lemma
$\mathbb E \lim_{s \downarrow 0} X_s \le \lim_{s \downarrow 0} \mathbb E X_s = 0$, so
$\lim_{s \downarrow 0} X_s = 0$ almost surely.

## Depends on

- [The number of blocks of a Λ-coalescent is asymptotic to the speed function](the-number-of-blocks-of-a-coalescent-is-asymptot.md)

## Expansion

A sound expansion follows the source proof of Theorem 2, which strengthens the martingale estimates used
for the almost sure statement. The hypothesis $\Lambda(\{0\}) < \Lambda([0, 1])$ is the source's standing
assumption that $\Lambda$ is not a multiple of $\delta_0$; the corresponding moment statement for
Kingman's coalescent is not part of this result.

- Define $\nu(dx)=x^{-2}\Lambda(dx)$, $\psi(q)=\int_{[0,1]}(e^{-qx}-1+qx)\,\nu(dx)$, $v(t)=\inf\{s>0:\int_s^\infty dq/\psi(q)<t\}$, $\tau_{n_0}=\inf\{s>0:N(s)\le n_0\}$, the random variable $X_z$ by $N(z)=v(X_z+z)$, and, for fixed $z>0$, $M_t=\log\frac{N(t\wedge\tau_{n_0})}{v(X_z+t\wedge\tau_{n_0})}+\int_z^{t\wedge\tau_{n_0}}\bigl(\frac{\psi(N(r))}{N(r)}-\frac{\psi(v(X_z+r))}{v(X_z+r)}+h(r)\bigr)\,dr$ for $t\ge z$, where $h(s)\,ds=E[d\log N(s)\mid\mathcal F_s]+\frac{\psi(N(s))}{N(s)}\,ds$ is the drift correction of Proposition 7 (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 2, (3), and Section 3, (8), p. 5; Section 4, (17), p. 8, Proposition 7, p. 9, (29), p. 13, and (32), p. 16).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is the larger of the integers of Lemmas 19 and 20, then $M$ is a martingale with $M_z=0$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 16).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as in the previous step, then for every $c>0$ the process $S^{(c)}_t=\exp\bigl(cM_t-c^2C(t-z)/2\bigr)$, $t\ge z$, with $C$ the constant of Proposition 7, is a supermartingale started from $S^{(c)}_z=1$ (used without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 16, citing Barlow, Jacka and Yor, 1986, Proposition 4.2.1).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then $P\bigl(\sup_{t\in[z,s]}M_t>x\bigr)\le\exp\bigl(-x^2/(2C(s-z))\bigr)$ for every $x>0$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, pp. 16–17).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then for every $c>0$ the process $S^{(-c)}_t=\exp\bigl(-cM_t-c^2C(t-z)/2-\frac{c^2}{2}\sum_{r\le t}(\Delta_rM)^2\bigr)$, $t\ge z$, is a supermartingale (used without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 17, citing Barlow, Jacka and Yor, 1986, Proposition 4.2.1).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$, $\Lambda([0,1])=1$ and $n_0$ is as above, then for every $c>0$ the process $E^{(c)}(t)=\exp\bigl(c\sum_{r\in[z,t]}(\Delta_rM)^2-e^{9c/4}K_0(t-z)\bigr)$, $t\ge z$, with $K_0$ the constant of Lemma 20, is a nonnegative supermartingale started from $E^{(c)}(z)=1$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, pp. 17–18, using Lemma 20, p. 25).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then $P\bigl(\inf_{t\in[z,s]}M_t<-x\bigr)=O(r(x;s-z))$ for $x>2K_0(s-z)$, where $r(x;s)=\exp\{-x\sqrt{\log[x/(K_0s)]}/4\}$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 18).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then $P\bigl(\sup_{t\in[0,s]}\bigl|\log\frac{N(t\wedge\tau_{n_0})}{v(t\wedge\tau_{n_0})}\bigr|\le2(x+Cs)\bigr)\ge1-O(r(x;s))$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, (33), p. 18, by Lemmas 9 and 10, pp. 11–12, and $\lim_{z\to0}X_z=0$, Lemma 11, p. 13).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$, then $\Xi_s=\sup_{t\in[0,s]}|\log(N(t)/v(t))|$ satisfies $P(\Xi_s>x)=O(r(x;s))$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$, then for every $d\ge1$ there is $D(d)<\infty$ with $E\bigl(\sup_{t\in[0,s]}|N(t)/v(t)|^d\bigr)<D(d)$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, (34), p. 19).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$, then for every $d\ge1$ there is $D(d)<\infty$ with $E\bigl(\sup_{t\in[0,s]}|N(t)/v(t)-1|^d\bigr)<D(d)$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- Prove that when $\operatorname{supp}(\Lambda)\subset[0,1/4]$ the bound (34) and the almost sure convergence $N(t)/v(t)\to1$ as $t\to0$ of Theorem 1 give, by dominated convergence, $\lim_{s\downarrow0}E\bigl[\sup_{0<t\le s}|N(t)/v(t)-1|^d\bigr]=0$ for every $d\ge1$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- Prove that the number-of-blocks processes of the $\Lambda$- and $\Lambda_{1/4}$-coalescents, with $\Lambda_{1/4}(dx)=\Lambda(dx)\mathbf 1_{[0,1/4]}(x)$, can be coupled so that $N_{1/4}(t)\ge N(t)$ for all $t\ge0$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19, from the coupling in the proof of Lemma 14, p. 15).
- Prove that $\sup_{t\in[0,s]}v_{1/4}(t)/v(t)<\infty$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- Prove that the bound (34) for the $\Lambda_{1/4}$-coalescent implies (34), with a different constant $D(d)$, for the $\Lambda$-coalescent (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).

## Sources

- J. Berestycki, N. Berestycki and V. Limic, "The Λ-coalescent speed of coming down from infinity", Annals of Probability 38 (2010), 207–233, <https://doi.org/10.1214/09-AOP475>, preprint <https://arxiv.org/abs/0807.4278>, Section 3, Theorem 2, equation (11); proof in Section 4.3.
- J. Berestycki, N. Berestycki and V. Limic, "The Λ-coalescent speed of coming down from infinity", arXiv:0807.4278v3 (IMS electronic reprint of Annals of Probability 38(1) (2010), 207–233), read.
