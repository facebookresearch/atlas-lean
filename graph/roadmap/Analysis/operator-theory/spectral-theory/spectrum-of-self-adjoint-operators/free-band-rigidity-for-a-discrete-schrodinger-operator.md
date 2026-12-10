# Free-band rigidity for a whole-line discrete Schrödinger operator

Let $(b_n)_{n\in\mathbb Z}$ be a bounded sequence of real numbers, and let $W$ be the operator on $\ell^2(\mathbb Z)$ defined by

$$(Wu)_n=u_{n-1}+b_nu_n+u_{n+1}.$$

Let $W_0$ be the free operator, the case $b_n=0$ for every $n$. If the **entire spectrum** of $W$ lies in $[-2,2]$, that is, $\sigma(W)\subset[-2,2]$, then $W=W_0$: $b_n=0$ for every $n$.

## Expansion

Derived here, not stated by the cited sources. This section rewrites the theorem in a second common normalisation, gives an elementary proof with tent functions, and explains why the whole spectrum, not only the essential spectrum, has to lie in the band.

### A second normalisation

Let $S$ be the shift $(Sx)_n=x_{n-1}$ on $\ell^2(\mathbb Z)$, so that $(S^*x)_n=x_{n+1}$. For a bounded real sequence $v=(v_n)_{n\in\mathbb Z}$, let $M_vx=(v_nx_n)_n$ and

$$H_v=2I-S-S^*+M_v,\qquad (H_vx)_n=2x_n-x_{n-1}-x_{n+1}+v_nx_n.$$

The operator $W$ of the statement is $S+S^*+M_b$. Taking $b=-v$ gives $H_v=2I-W$, so $\sigma(H_v)=\{2-\lambda:\lambda\in\sigma(W)\}$. Alternatively, the unitary involution $(Jx)_n=(-1)^nx_n$ reverses the sign of each shift and commutes with $M_v$, so $JH_vJ=2I+S+S^*+M_v$, which is $2I+W$ for $b=v$. Either way, $\sigma(H_v)\subset[0,4]$ exactly when the corresponding $W$ has $\sigma(W)\subset[-2,2]$. In this normalisation the theorem reads: if the entire spectrum of $H_v$ lies in $[0,4]$, then $v_n=0$ for every $n$. No decay, summability or sign assumption on $v$ is needed.

Fourier series identify $\ell^2(\mathbb Z)$ with $L^2([0,2\pi])$ and turn $S$ into multiplication by $e^{it}$, so $W_0$ becomes multiplication by $2\cos t$ and $\sigma(W_0)=[-2,2]$. This interval is the free band of the title, and $\sigma(H_0)=[0,4]$. In particular, the zero potential is the only bounded real $v$ with $\sigma(H_v)=[0,4]$.

### An elementary proof

The following proof adapts the tent-function argument of Paulin's Exercise E.53(4) and its correction, where $H_a$ is written $u_a$ and the hypothesis is $\operatorname{Sp}(u_a)=[0,4]$. The argument uses only the containment $\sigma(H_v)\subset[0,4]$, so by the second normalisation it proves the theorem as stated.

The two shifts are unitary adjoints of one another, and $M_v$ is bounded and self-adjoint because $v$ is bounded and real. Thus $H_v$ is bounded and self-adjoint. Conjugation by $J$ gives

$$JH_vJ=4I-H_{-v}.$$

The lower and upper spectral bounds therefore give two *lower* bounds: $H_v\ge0$ and $H_{-v}=J(4I-H_v)J\ge0$. The second, which comes from the upper edge of the band, matters for a potential of changing sign.

For an integer $p\ge1$, take the unnormalised tent $t_p(n)=\max(1-|n|/p,0)$. At each fixed site it tends to $1$. Exactly $2p$ of its consecutive differences have size $1/p$ and the others vanish, so

$$\langle H_0t_p,t_p\rangle=\sum_n |t_p(n+1)-t_p(n)|^2=\frac{2}{p}.$$

Put $c_p=\sum_n v_n t_p(n)^2$, a finite sum. Then $\langle H_{\pm v}t_p,t_p\rangle=2/p\pm c_p$, and the two positivity bounds give $|c_p|\le 2/p$. Hence

$$0\le \langle H_v t_p,t_p\rangle \le \frac{4}{p}.$$

Fix $k\in\mathbb Z$ and let $\delta_k$ be its unit vector. Cauchy–Schwarz for the positive semidefinite form $(x,y)\mapsto\langle H_vx,y\rangle$ yields

$$|(H_vt_p)_k|^2\le \langle H_vt_p,t_p\rangle\,\langle H_v\delta_k,\delta_k\rangle \le \frac{4}{p}\,(2+v_k).$$

So $(H_vt_p)_k\to0$. Its coordinate formula uses only $t_p(k-1)$, $t_p(k)$ and $t_p(k+1)$, each tending to $1$, so it tends to $2-1-1+v_k=v_k$. Hence $v_k=0$ at every site.

In Paulin's correction, the identity for $J$ is part (4)(a), the tents and the value $2/p$ are part (4)(b), and the Cauchy–Schwarz step and the limit at a fixed site are part (4)(e). His parts (4)(c) and (4)(d) find spectrum below $0$ when $\liminf_p c_p<0$, by a Rayleigh quotient, and spectrum above $4$ when $\limsup_p c_p>0$, by applying (4)(c) to $-v$ together with (4)(a); there $c_p$ is written $f_a(\phi_p)$. The bound $|c_p|\le 2/p$ is a quantitative form of these two steps.

### Why the entire spectrum matters

An unchanged **essential** band does not suffice. For a [single nonzero impurity](../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/lattice-hopping-models/impurity-bound-state-in-a-tight-binding-chain.md) of strength $F$, take site energy $2$ and hopping amplitude $1$. The essential band remains $[0,4]$, but $2+\operatorname{sgn}(F)\sqrt{F^2+4}$ is an eigenvalue outside it. For a general bounded $v\ne0$ the conclusion is an **outlying spectral point**, not necessarily an eigenvalue.

## Depends on

- [The sequence space $\ell^2(\mathbb Z)$](../almost-mathieu-operator/ell-two.md)

## Proof depends on

- [Positivity iff spectrum nonnegative](positive-iff-spectrum-nonneg.md)
- [Cauchy–Schwarz for a positive semidefinite Hermitian form](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- R. Killip and B. Simon, *Sum rules for Jacobi matrices and their applications to spectral theory*, Annals of Mathematics 158 (2003), 253–321, doi:10.4007/annals.2003.158.253. The refereed version of the preprint cited next. Locators are those of arXiv:math-ph/0112008v2.
- R. Killip and B. Simon, *Sum rules for Jacobi matrices and their applications to spectral theory*, preprint arXiv:math-ph/0112008v2 (2004), Theorem 10.1, p. 313 (PDF page 61), <https://arxiv.org/abs/math-ph/0112008v2>.
- Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique*, lecture notes, Université Paris-Sud and Université Paris-Saclay, 2018–2019, [Exercise E.53(4), pp. 149–150](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=149), [correction, pp. 194–195](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=194). Paulin attributes the statement of E.53(4), that $a=0$ when $a$ is real and $\operatorname{Sp}(u_a)=[0,4]$, to Killip and Simon, and refers to S. Akkouche, §4, for a simplified proof.
