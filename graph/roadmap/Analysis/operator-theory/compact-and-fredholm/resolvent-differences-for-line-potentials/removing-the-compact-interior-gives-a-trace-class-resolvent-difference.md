# Removing the compact interior gives a trace-class resolvent difference

**Lemma (Teschl, §9.7, proof of Lemma 9.35, pp. 251–252).** Let $q$ be real and locally integrable on $\mathbb R$, with $\int_j^{j+1}|q(x)|\,dx\to 0$ as $|j|\to\infty$ through integers. For an integer $n\ge 1$, put $q_n(x)=q(x)\mathbf{1}_{\{|x|>n\}}$. For $v=q$ or $v=q_n$, let $H_v$ be the self-adjoint operator on $L^2(\mathbb R)$ associated with the form $\|u'\|_2^2+\int_{\mathbb R}v(x)|u(x)|^2\,dx$ on $H^1(\mathbb R)$. If $-\lambda<0$ lies strictly below both spectra, then, with $I$ the identity operator,

$$
(H_q+\lambda I)^{-1}-(H_{q_n}+\lambda I)^{-1}
$$

is trace class.

## Proof

Put $w=q-q_n$, which is integrable and supported on $[-n,n]$. Write $a_v[u]$ for the form of $H_v+\lambda I$ and $a_v[u_1,u_2]$ for the corresponding sesquilinear form, linear in the second argument. Both potentials have bounded absolute unit-interval masses. By the estimate in Teschl’s proof of Lemma 9.33, for each $v$ there is a finite $b_v\ge 0$ such that $|\int_{\mathbb R}v|u|^2|\le \tfrac12\|u'\|_2^2+b_v\|u\|_2^2$. If $\delta_v=\lambda+\inf\sigma(H_v)>0$, then $a_v[u]\ge\delta_v\|u\|_2^2$ and $\tfrac12\|u'\|_2^2\le a_v[u]+b_v\|u\|_2^2$. These inequalities, together with the upper bound from the same potential estimate, make each $a_v[u]^{1/2}$ equivalent to the $H^1$ norm.

Let $R_n=(H_{q_n}+\lambda I)^{-1}$ and $T=R_n^{1/2}$. The square root $T$ maps $L^2$ onto the form domain $H^1$, with $a_{q_n}[Tf]=\|f\|_2^2$. For each $x$, evaluation of the continuous representative of $Tf$ at $x$ is bounded in $f$ by the translated unit-interval estimate (Teschl, (9.119)). Let $h_x\in L^2$ represent it: $(Tf)(x)=\langle h_x,f\rangle$. Write $G_n(-\lambda;x,y)$ for the Green kernel of $R_n$. Teschl’s formula (9.27)–(9.28) gives a continuous kernel, since its two products of continuous solutions agree on the diagonal. For a smooth compactly supported $f$, $(R_nf)(x)=\langle Th_x,f\rangle$. Comparison with the Green formula, using continuity in $y$, gives $G_n(-\lambda;x,y)=\overline{(Th_x)(y)}$. In particular, $G_n(-\lambda;x,x)=\|h_x\|_2^2$.

Define $K=|w|^{1/2}T$. Applying Parseval to $h_x$ and summing $\|Ke_m\|_2^2$ over an orthonormal basis $(e_m)$ gives, by Tonelli,

$$
\|K\|_{\mathrm{HS}}^2=\operatorname{tr}(|w|^{1/2}R_n|w|^{1/2})=\int_{\mathbb R}|w(x)|G_n(-\lambda;x,x)\,dx<\infty.
$$

The integral is finite because the diagonal is bounded on $[-n,n]$. The product in the trace is understood as its bounded extension $KK^*$. Let $S$ be multiplication by $\operatorname{sgn}(w)$ and set $B=K^*SK$. Since $S$ is bounded, $SK$ is Hilbert–Schmidt, so $B$ is trace class as a product of two Hilbert–Schmidt operators (Teschl, Lemma 6.14).

Set $F=I+B$. Then $\langle f,Fg\rangle=a_q[Tf,Tg]$. The equivalence of the two shifted form norms gives $a_q[u]\ge c\,a_{q_n}[u]$ for some $c>0$, so $F\ge cI$ and $F^{-1}$ is bounded. Testing $TF^{-1}Tg$ against $Tf$ in the full shifted form gives $a_q[Tf,TF^{-1}Tg]=\langle Tf,g\rangle$. Since $Tf$ ranges over the form domain, $TF^{-1}T=(H_q+\lambda I)^{-1}$, as in Teschl’s form-resolvent identity (6.44). Subtracting $R_n=T^2$ yields

$$
(H_q+\lambda I)^{-1}-R_n=-R_n^{1/2}(I+K^*SK)^{-1}K^*SKR_n^{1/2}.
$$

The right-hand side is trace class by the ideal property.

## Depends on

- [Whole-line potential form from unit-interval masses](whole-line-potential-form-from-unit-interval-masses.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=263), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, (9.119), p. 250, proof of Lemma 9.33, p. 251, and compact-interior comparison in the proof of Lemma 9.35, pp. 251–252; §9.2, Lemma 9.7, (9.27)–(9.28), p. 225, for the continuous Green kernel, and Lemma 9.12, (9.35)–(9.36), p. 229, for the diagonal criterion with the full resolvent; §6.3, Lemmas 6.11 and 6.14, pp. 165 and 167, for the Hilbert–Schmidt and trace-class steps; §6.5, Theorem 6.25, (6.44), p. 176, for the form-resolvent identity.
