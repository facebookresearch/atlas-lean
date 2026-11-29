# Euler-angle decomposition of SU(2)

Every $2\times2$ special unitary matrix is a product $U_3(\alpha)U_2(\beta)U_3(\gamma)$ of spin-one-half rotations about the third, second and third axes, with $0\le\alpha<2\pi$, $0\le\beta\le\pi$ and $0\le\gamma<4\pi$; the three angles are unique when $0<\beta<\pi$.

**Theorem.** Let $U_2,U_3$ be the spin-one-half rotation operators about the second and third coordinate axes. Every $U\in SU(2)$ has the form

$$
U=\begin{pmatrix}a&-\overline b\\ b&\overline a\end{pmatrix},\qquad |a|^2+|b|^2=1,
$$

and for $\alpha,\beta,\gamma\in\mathbb R$

$$
U_3(\alpha)U_2(\beta)U_3(\gamma)=\begin{pmatrix}\cos\frac\beta2\,e^{-i(\alpha+\gamma)/2}&-\sin\frac\beta2\,e^{-i(\alpha-\gamma)/2}\\ \sin\frac\beta2\,e^{i(\alpha-\gamma)/2}&\cos\frac\beta2\,e^{i(\alpha+\gamma)/2}\end{pmatrix}.
$$

Hence for every $U\in SU(2)$ there are $\alpha\in[0,2\pi)$, $\beta\in[0,\pi]$ and $\gamma\in[0,4\pi)$ with $U=U_3(\alpha)U_2(\beta)U_3(\gamma)$, and necessarily $\beta=2\arccos|a|$. If $ab\ne0$, equivalently $0<\beta<\pi$, the triple in these ranges is unique. If $b=0$ ($\beta=0$) only $\alpha+\gamma$ is determined, modulo $4\pi$; if $a=0$ ($\beta=\pi$) only $\alpha-\gamma$ is determined, modulo $4\pi$.

The ranges matter: $\gamma$ runs over $[0,4\pi)$ because $U_3$ has period $4\pi$, and replacing $\alpha$ by $\alpha+2\pi$ changes the product to its negative. Through the two-to-one homomorphism from $SU(2)$ onto the rotation group, the decomposition gives the usual Euler angles of a rotation, where all three angles may be taken modulo $2\pi$.

## Depends on

- [Spin-one-half rotation operators](spin-half-rotation-operator.md)

## Proof depends on

- [Spin-one-half rotation operators](spin-half-rotation-operator.md)

## Expansion

The form of $U$ follows from $U^*U=I$ and $\det U=1$. The product formula is a multiplication of the three explicit matrices. Given $a,b$, put $\beta=2\arccos|a|\in[0,\pi]$, so $\cos(\beta/2)=|a|$ and $\sin(\beta/2)=|b|$; it remains to solve $-(\alpha+\gamma)/2\equiv\arg a$ and $(\alpha-\gamma)/2\equiv\arg b$ modulo $2\pi$ when $a\ne0\ne b$. The linear map $(\alpha,\gamma)\mapsto(-(\alpha+\gamma)/2,(\alpha-\gamma)/2)$ has determinant $1/2$, and the preimage of $(2\pi\mathbb Z)^2$ is the lattice $L=\{(2\pi p,2\pi q):p+q\text{ even}\}$. The rectangle $[0,2\pi)\times[0,4\pi)$ is a fundamental domain of $L$: translating by $(2\pi,\pm2\pi)$ brings $\alpha$ into $[0,2\pi)$, then $(0,4\pi)$ brings $\gamma$ into $[0,4\pi)$, and two points of the rectangle differing by an element of $L$ coincide. This gives existence and uniqueness for $ab\ne0$; the cases $a=0$ or $b=0$ need only one of the two congruences.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 6-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_06.html#Ch6-S6)); the source obtains the amplitudes for an arbitrary rotation by composing rotations about the third, second and third axes through Euler angles, in its convention of rotating the coordinate system.
