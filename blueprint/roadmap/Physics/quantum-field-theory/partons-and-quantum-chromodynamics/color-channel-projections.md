# Singlet and octet projections of a quark–antiquark pair

**Definition.** Identify the color space $\mathbb C^3\otimes\overline{\mathbb C^3}$ with $M_3(\mathbb C)$ by $e_i\otimes\bar e_j\mapsto E_{ij}$. Endow it with the inner product $\langle X,Y\rangle=\operatorname{tr}(X^\dagger Y)$. The singlet and octet projections are the complex-linear maps

$$
P_1(X)=\frac{\operatorname{tr}X}{3}I_3,
\qquad P_8(X)=X-P_1(X).
$$

## Reading the two outputs

Every matrix is the sum of its scalar and traceless parts. Their intersection is zero and $\langle I_3,Y\rangle=\operatorname{tr}Y$, so the maps project orthogonally onto complementary complex subspaces of dimensions one and eight. The color action $U\otimes\bar U$ becomes $X\mapsto UXU^\dagger$ for $U\in SU(3)$; it fixes $I_3$ and preserves the trace. Thus both maps commute with the color action.

For example, $P_1(E_{11})=I_3/3$ and $P_8(E_{11})=\operatorname{diag}(2,-1,-1)/3$. By contrast $E_{12}$ is traceless and belongs entirely to the octet. The labels refer to the dimensions of the channels, not to nine different flavors.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Tong, [*The Standard Model*](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf), §3.1.4, Eq. (3.25), and §3.3.1, Eq. (3.83), for the singlet–adjoint decomposition and its scalar and traceless matrix parts.
- N. Brambilla, A. Pineda, J. Soto and A. Vairo, [*Effective-field theories for heavy quarkonium*](https://arxiv.org/pdf/hep-ph/0410047v2), Eq. (59) in the open version: the singlet has color matrix $I_3/\sqrt{3}$ and the octet uses traceless generators. Taking the trace isolates the singlet coefficient.
