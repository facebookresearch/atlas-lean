# Optimal transmission through one intermediate projection

Fix input and output subspaces of dimension $r\ge1$ in $\mathbb C^d$. Write $E,F:\mathbb C^r\to\mathbb C^d$ for isometries onto them. After passing an input through one orthogonal projection $M$ and projecting onto the output, the transfer in these coordinates is $X=F^*ME$. There is **no renormalization** after $M$. Write $c_1\ge\cdots\ge c_r$ for the singular values of $F^*E$ (the principal cosines), and $p=\dim(\operatorname{ran}E\cap\operatorname{ran}F)$. For every $M$ the individual transmission amplitudes obey

$$\sigma_i(X)\le h_i:=\frac{1+c_i}{2},\qquad 1\le i\le r.$$

One projection onto principal bisectors attains all these bounds at once. Among projections of prescribed rank $m$, the **full** envelope can be attained exactly when $r\le m\le d-r+p$. If $0\le m<r$, the componentwise maximum is instead $(h_1,\ldots,h_m,0,\ldots,0)$, again attained simultaneously. No claim of this truncated formula is made for an excessively large prescribed rank.

The sum of singular values $\|X\|_*$ is called the nuclear score. Equality at its unrestricted maximum $\sum h_i$ is characterized below for every intermediate projection, including arbitrary pairings of right-angle directions. In principal frames put $U=2M-I$ and $\delta=\sum h_i-\|X\|_*$. If $c_r>0$ one has the quantitative estimate

$$\|UE-F\|_{HS}\le 2\sqrt{1+1/c_r}\,\sqrt\delta.$$

This controls the reflected **input frame**, not the action of $M$ on unused ambient directions. The square-root power cannot be improved in general even for two lines with a fixed positive principal cosine.

## Depends on

- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values/singular-values.md): we use decreasing singular values with multiplicity, indexed here from one. Their squares are the eigenvalues of $X^*X$, so for an input coefficient vector $x$ the transmitted squared norm is $\|Xx\|^2$. Changes of orthonormal endpoint frames preserve all amplitudes. By a singular value decomposition choose principal frames with $F^*E=D=\operatorname{diag}(c_1,\ldots,c_r)$. If $e_i,f_i$ denote their columns, then $\langle f_i,e_j\rangle=c_i\delta_{ij}$; $c_i=1$ means $e_i=f_i$, and the multiplicity of one is $p$ since orthogonal projection onto the other endpoint preserves precisely the vectors already in that subspace.

## Proof depends on

- [Weyl's inequality (upper bound), matrix form](eigenvalues-add-le.md): $U=2M-I$ is a self-adjoint unitary, and $2X=D+Z$ for the contraction $Z=F^*UE$. For a square matrix $A$ let $H(A)$ be the Hermitian block matrix with zero diagonal blocks and off-diagonal blocks $A,A^*$ in that order. Its eigenvalues are the positive and negative signed copies of the singular values (including multiplicities of zero), as seen on singular vector pairs. Since $H(D+Z)=H(D)+H(Z)$, Weyl's upper bound with the largest eigenvalue of $H(Z)$ gives $2\sigma_i(X)\le c_i+\|Z\|\le c_i+1$ for $1\le i\le r$.

The vectors $b_i=(e_i+f_i)/\sqrt{2(1+c_i)}$ are orthonormal. If $M$ projects onto the first $l$ of them, $F^*ME$ is diagonal with entries $h_i$ for $i\le l$ and zero otherwise. With $l=r$ this attains the full bound; taking $l=m<r$ is optimal since $X$ cannot have rank exceeding $M$. These are constructions, not restrictions that an optimizer be diagonal in preselected principal planes.

**Exact unrestricted deficit.** Choose a unitary polar factor $W$ of $X$ (extend the polar isometry across any kernel), so $\operatorname{Re}\operatorname{tr}(W^*X)=\|X\|_*$. The squared Hilbert–Schmidt norm is the trace of the adjoint times the matrix. Then

$$4\delta=\|UE-FW\|_{HS}^2+\|(W-I)D^{1/2}\|_{HS}^2.$$

Indeed the first square is $2r-2\operatorname{Re}\operatorname{tr}(W^*Z)$, using that $UE$ and $FW$ are isometries. The second is $2\operatorname{tr}D-2\operatorname{Re}\operatorname{tr}(W^*D)$. Adding gives the identity by $D+Z=2X$. Vanishing of the score deficit is equivalent to attaining *each* component bound because all component deficits are nonnegative.

**All full optimizers.** In the fixed principal frames, choose any unitary $W$ equal to the identity on $\operatorname{ran}D$. It is arbitrary on $\ker D$, which pairs the input and output spaces associated with right angles. Define

$$L_+(W)=\operatorname{ran}(E+FW),\qquad L_-(W)=\operatorname{ran}(E-FW).$$

Every full optimizer, and only those optimizers, is projection onto $L_+(W)\oplus K$ for some such $W$ and some subspace $K\subseteq(\operatorname{ran}E+\operatorname{ran}F)^\perp$. To see necessity, the squared deficit forces $UE=FW$ and $(W-I)D^{1/2}=0$. As $U^2=I$, it swaps the frames $E,FW$, hence acts as $+I$ on $L_+$ and $-I$ on $L_-$. Conversely, $E^*FW=DW=D$ shows these two spaces are orthogonal, with Gram matrices $2(I+D)$ and $2(I-D)$ respectively for their defining columns. Their sum contains both endpoint spaces and is exactly their span. The prescribed projection has a reflection swapping $E,FW$, and $W^*X=(D+I)/2$; hence it attains all the claimed amplitudes. This treats common directions, repeated nonzero angles and arbitrary unitary pairings at zero cosines. The two dimensions are $r$ and $r-p$; the free complement has dimension $d-2r+p$. Varying $\dim K$ now proves the supporting rank interval, and shows why increasing the rank all the way to $d$ does not usually preserve optimality.

For completeness, there is also a frame-independent equality test for the truncated envelope $0<m<r$. Put $P=EE^*$ and $Q=FF^*$. For a unitary polar factor $W$ of $X$,

$$2\|X\|_*=\operatorname{tr}\big(M(P+Q)\big)-\|M(E-FW)\|_{HS}^2.$$

The top $r$ eigenvalues of $P+Q$ are $1+c_i$. Indeed $e_i+f_i$ and each nonzero $e_i-f_i$ have eigenvalues $1+c_i$ and $1-c_i$; these orthogonal directions span the endpoints, and the orthogonal complement is killed. The maximum trace against a rank-$m$ projection is the sum of the top $m$ eigenvalues: in an eigenbasis its diagonal weights lie in $[0,1]$ and sum to $m$. Thus a rank-$m$ projection gives equality precisely if its range contains the eigenspaces strictly above the cutoff $1+c_m$, is contained in those at or above that cutoff, and there is a unitary $W$ with $ME=MFW$. Necessity follows from the identity, since even at a tie all larger eigenvalues must get weight one and all smaller ones weight zero. For sufficiency use the same expansion with that $W$ in $2\operatorname{Re}\operatorname{tr}(W^*X)$; this is bounded above by $2\|X\|_*$ by singular value decomposition, so the truncated score attains its maximum. At $m=0$ the only projection is zero.

**Rigidity and sharpness.** If $c_r>0$, the second square in the deficit identity dominates $c_r\|W-I\|_{HS}^2$. The triangle inequality for $UE-F=(UE-FW)+F(W-I)$ and Cauchy–Schwarz give the stated bound. The frame alignment here is the polar alignment of the endpoints; when a right angle is present an optimizer itself may freely change that pairing. To test the exponent with $r=1$, take real unit vectors at angles zero and $\theta$, $0<\theta<\pi/2$, in a plane. Project onto the line at angle $\theta/2+\eta$. For small $\eta$ the transmission amplitude is $\cos(\theta/2+\eta)\cos(\theta/2-\eta)=h_1-\sin^2\eta$. Reflection sends the input to angle $\theta+2\eta$, so its distance from the aligned output is exactly $2|\sin\eta|$. The cosine is fixed but the score deficit is quadratic in this nonzero frame error.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, and (2.5), printed p. 64, for orthogonal projections and the vector expectation convention. The transmission model, simultaneous singular-value envelope, equality and rank classifications, deficit identity and rigidity estimate are deductions here.
