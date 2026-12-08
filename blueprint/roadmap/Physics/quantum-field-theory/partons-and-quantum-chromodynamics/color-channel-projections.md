# Singlet and octet color components of a quark–antiquark pair

**Definition.** For three colors the pair carries the representation $\mathbf 3\otimes\bar{\mathbf 3}=\mathbf 1\oplus\mathbf 8$. With $T^a=\lambda^a/2$ and $\operatorname{tr}(T^aT^b)=T_F\delta_{ab}$, $T_F=1/2$, the normalized color matrices of the singlet and octet components are respectively

$$
S\,\frac{I_3}{\sqrt{3}},\qquad
\sum_{a=1}^8 O^a\,\frac{T^a}{\sqrt{T_F}}.
$$

Here $S\in\mathbb C$ and $O^1,\ldots,O^8\in\mathbb C$ are the color amplitudes at fixed external coordinates. The first component lies on the scalar line and the second in the traceless subspace. The labels count color dimensions, not flavors.

## Expansion

To extract those components from a pair matrix $X$, identify $e_i\otimes\bar e_j$ with $E_{ij}$ and use $\langle X,Y\rangle=\operatorname{tr}(X^\dagger Y)$. The scalar direction $u=I_3/\sqrt3$ has unit norm. Its amplitude is $\langle u,X\rangle=\operatorname{tr}X/\sqrt3$; multiplying back by $u$ and subtracting from $X$ gives the derived projection maps

$$
P_1(X)=\frac{\operatorname{tr}X}{3}I_3,\qquad P_8(X)=X-P_1(X).
$$

The residual has trace zero and is orthogonal to $u$. These are complementary orthogonal projections of ranks one and eight. Color rotations act by $X\mapsto UXU^\dagger$; they preserve both $I_3$ and the trace, so they commute with the projections. For example, $P_1(E_{11})=I_3/3$ and $P_8(E_{11})=\operatorname{diag}(2,-1,-1)/3$, whereas $E_{12}$ belongs entirely to the octet.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Tong, [*The Standard Model*](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf), §3.1.4, Eq. (3.25), for the singlet–adjoint decomposition of the quark–antiquark color representation.
- N. Brambilla, A. Pineda, J. Soto and A. Vairo, [*Effective-field theories for heavy quarkonium*](https://arxiv.org/pdf/hep-ph/0410047v2), Eq. (48) for the scalar trace term and generator term of the quark–antiquark bilinear, and Eq. (59) for the normalization of the two color fields. The projection maps in the expansion are obtained from these components, not quoted as separately defined maps.
