# Free-band rigidity for a whole-line discrete Schrödinger operator

Let $v:\mathbb Z\to\mathbb R$ be bounded. On the complex Hilbert space $\ell^2(\mathbb Z)$ define

$$(H_vx)_n=2x_n-x_{n-1}-x_{n+1}+v_nx_n.$$

If the **entire spectrum** of $H_v$ is contained in $[0,4]$, then $v_n=0$ for every $n$. In particular, the only such potential with spectrum equal to the free band $[0,4]$ is the zero potential. No decay, summability or sign assumption on $v$ is needed.

## Proof

Write $L=H_0$ and $M_vx=(v_nx_n)_n$. The two shifts in $L$ are unitary adjoints of one another, and $M_v$ is bounded and self-adjoint because $v$ is bounded and real. Thus $H_v$ is bounded and self-adjoint on all of $\ell^2(\mathbb Z)$. The unitary involution $(Jx)_n=(-1)^n x_n$ reverses the sign of each shift and leaves $M_v$ unchanged. Consequently

$$JH_vJ=4I-H_{-v}.$$

The lower and upper spectral bounds now give two *lower* bounds: $H_v\ge0$ and $H_{-v}=J(4I-H_v)J\ge0$. The second bound, which uses the upper edge of the band, is important for a potential of changing sign.

For an integer $p\ge1$, take the unnormalised tent $t_p(n)=\max(1-|n|/p,0)$. At each fixed site it tends to $1$. Summation by parts on its finite support gives

$$\langle Lt_p,t_p\rangle=\sum_n |t_p(n+1)-t_p(n)|^2=\frac{2}{p}:=e_p,$$

since exactly $2p$ differences have size $1/p$. Put $b_p=\sum_n v_n t_p(n)^2$, a **finite** sum. Positivity for both $H_v$ and $H_{-v}$ gives $e_p+b_p\ge0$ and $e_p-b_p\ge0$. Hence $|b_p|\le e_p$ and

$$0\le \langle H_v t_p,t_p\rangle \le 2e_p=4/p.$$

Thus neither negative nor positive tent mass can persist. We have not identified its limit with a sum of the $v_n$, nor taken a Hilbert-space limit of the tents: the constant sequence $1$ is not in this space.

Finally fix $k\in\mathbb Z$ and let $\delta_k$ be its unit vector. Cauchy–Schwarz for the positive semidefinite form $(x,y)\mapsto\langle H_vx,y\rangle$ yields

$$|(H_vt_p)_k|^2\le \langle H_vt_p,t_p\rangle\,\langle H_v\delta_k,\delta_k\rangle \le (4/p)(2+v_k).$$

So $(H_vt_p)_k\to0$. But its coordinate formula only uses $t_p(k-1),t_p(k),t_p(k+1)$, each tending to $1$; it therefore tends to $2-1-1+v_k=v_k$. This proves $v_k=0$ at every site.

## Why the entire spectrum matters

An unchanged **essential** band does not suffice. For a [single nonzero impurity](../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/lattice-hopping-models/impurity-bound-state-in-a-tight-binding-chain.md) of strength $F$, take site energy $2$ and hopping amplitude $1$. The essential band remains $[0,4]$, but $2+\operatorname{sgn}(F)\sqrt{F^2+4}$ is an eigenvalue outside it. For general bounded $v\ne0$ the conclusion is an **outlying spectral point**, not necessarily an eigenvalue.

## Depends on

- [The sequence space $\ell^2(\mathbb Z)$](../almost-mathieu-operator/ell-two.md)

## Proof depends on

- [Positivity iff spectrum nonnegative](positive-iff-spectrum-nonneg.md)
- [Cauchy–Schwarz for a positive semidefinite Hermitian form](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique* (2018–2019), [E.53(4), pp. 149–150](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=149), [correction, pp. 194–195](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=194). Paulin attributes the rigidity result to R. Killip and B. Simon and cites S. Akkouche, §4, for the simplified argument. The exercise states equality with the free band; its proof only uses the two bounds, as above.
