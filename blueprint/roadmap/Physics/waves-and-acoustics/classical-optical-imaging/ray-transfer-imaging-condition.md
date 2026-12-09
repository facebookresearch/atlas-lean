# Ray-transfer criterion for imaging planes

In first-order meridional ray optics, two transverse planes are conjugate precisely when the output height is independent of input slope at each object height. With height first, the upper-right (slope-to-height) entry $B$ of the transfer matrix must vanish; the upper-left (height-to-height) entry $A$ is then the transverse magnification.

Take a centered system, light traveling towards increasing $z$, with $y$ positive upwards. Write the column as $(y,u)^{\mathsf T}$, where $u=n\theta$, $n>0$ and the small signed angle $\theta$ is positive when height increases along the ray. Angles are in radians. For a transfer matrix with rows $(A,B)$ and $(C,D)$ the output height is $Ay+Bu$. The criterion concerns an admitted pencil with at least two distinct slopes at the same object height: subtract their output heights to obtain $B(u_1-u_2)$. It is a first-order statement, not a claim that marginal rays in a real lens meet exactly.

## Composing a system

Propagation through axial distance $d$ in a homogeneous medium of index $n$ preserves $u$ and adds $du/n$ to the height. At a spherical interface the height is continuous and the reduced slope decreases by $\Phi y$, where $\Phi=(n_2-n_1)/R$ and $R$ is positive if the center of curvature is on the outgoing side. Thus the elementary matrices are

$$
T_n(d)=\begin{pmatrix}1&d/n\\0&1\end{pmatrix},\qquad S(\Phi)=\begin{pmatrix}1&0\\-\Phi&1\end{pmatrix}.
$$

Apply the first element encountered on the right. For a thin lens in air of nonzero focal length $f$, the two surface powers add to $1/f$. Put a real object at $z=-s$ with $s>0$, the lens at zero and a trial image plane at signed coordinate $q$. The product $T_1(q)S(1/f)T_1(s)$ has first row

$$
A=1-q/f,\qquad B=s+q-sq/f.
$$

If $s\ne f$, the conjugate plane is $q=fs/(s-f)$ and $A=-q/s$. A negative $q$ locates the backward extensions of the outgoing rays, not a screen image. If $s=f>0$, then $B=f$ for every finite $q$: rays from one point emerge parallel, not at a finite conjugate. The signs here use a positive *distance* $s$ for the real object; its axial *coordinate* is negative.

## Depends on

- [Paraxial refraction at a spherical surface](../geometrical-optics/paraxial-refraction-at-a-spherical-surface.md)
- [Thin-lens equation and lensmaker's formula](../geometrical-optics/thin-lens-equation.md)

## Proof depends on

- [Paraxial refraction at a spherical surface](../geometrical-optics/paraxial-refraction-at-a-spherical-surface.md)
- [Thin-lens equation and lensmaker's formula](../geometrical-optics/thin-lens-equation.md)

## Sources

- S. Konijnenberg, A. J. L. Adam and H. P. Urbach, *Interactive Optics*, TU Delft, [“Ray Vectors and Ray Matrices”](https://interactivetextbooks.tudelft.nl/interactive-optics/content/Chap2_Geometrical_optics/GeometricalOptics_2022_01Clean.html#ray-vectors-and-ray-matrices) and [“Imaging with a Thin Lens”](https://interactivetextbooks.tudelft.nl/interactive-optics/content/Chap2_Geometrical_optics/GeometricalOptics_2022_01Clean.html#imaging-with-a-thin-lens). The book puts reduced angle first: its slope-to-height entry is $C$, so $C=0$ gives imaging with magnification $D$. Swapping coordinates exchanges both diagonal entries and both off-diagonal entries.
