# Curvature and the helical rim of a Dini sheet

Give a tractrix profile a vertical displacement as it turns about the vertical axis. The result has constant negative Gaussian curvature, yet its two principal bends vary along the profile. The screw pitch also separates successive turns that project to the same point of the horizontal plane.

## Expansion

- Fix $a>0$, $C=\sqrt{1+a^2}$, and write $e_r=(\cos u,\sin u,0)$, $e_\theta=(-\sin u,\cos u,0)$, $e_z=(0,0,1)$. Set $h(v)=\cos v+\log\tan(v/2)$. The Dini sheet is the image of $X(u,v)=\sin v\,e_r+(au+h(v))e_z$ for $u\in\mathbb R$, $0<v<\pi/2$. Increasing $u$ by $s$ rotates the point by $s$ and translates it vertically by $as$; one full turn changes height by $2\pi a$. In particular the sheet is not a single height graph over its horizontal projection.
- The radius $r=\sqrt{x^2+y^2}$ and height $z$ recover $v=\arcsin r$ and $u=(z-h(v))/a$. Together with the positive area density below this gives a smooth embedding of the open parameter strip. It is proper into the complement of the axis and the rim helix $L(u)=e_r+au e_z$: a finite limit with $r=1$ requires $v\to\pi/2$ and $u\to z/a$, whereas a limit with $r=0$ lies on the axis. It is not proper into all of three-space.
- In the basis $X_u,X_v$, the metric coefficients are $E=a^2+\sin^2v$, $F=a\cos v\cot v$, $G=\cot^2v$. Hence for every Borel set $B$ in the strip the image has area $\int_B C\cos v\,du\,dv$. A curve with $u$ fixed reaches the limiting helix in finite length: its remaining length from $v$ is $-\log\sin v$.
- Choose the normal in the direction $X_u\times X_v$, namely $N=(\cos v\,e_r+a e_\theta-\sin v\,e_z)/C$. With $S=-dN$ the scalar second-form coefficients in parameter order are $(b_{uu},b_{uv},b_{vv})=(-\sin v\cos v,a\cos v,\cot v)/C$. The eigenvalues of the metric inverse times this form are $k_1=-\cot v/C$ and $k_2=\tan v/C$.
- The product is $K=-1/C^2$, but the averaged mean is $H=(\tan v-\cot v)/(2C)$. It vanishes only on the helix $v=\pi/4$, not on an open patch. Nor is this a surface of revolution: a continuous group of rotations preserving the sheet would preserve its signed mean (the transported normal agrees by continuity). Each level of the strictly increasing $H(v)$ is a nonplanar helix and contains no circle of rotation.
- At a fixed base point the two exceptional **signed** offset distances are $-C\tan v$ and $C\cot v$. For any other $t$ the offset is a regular local patch after shrinking the neighbourhood. Applying the parallel-sheet law there gives $K_t=-1/[(C+t\cot v)(C-t\tan v)]$. This is a local curvature at the offset of $X(u,v)$, not an assertion of a globally embedded parallel surface.
- Near a point on $L$, lift the polar angle to $u$ on the adjoining branch. In radial coordinates $z-au=x-\operatorname{artanh}x$ with $x=\sqrt{1-r^2}$. As $r\uparrow1$ this is $-(2^{3/2}/3)(1-r)^{3/2}+O((1-r)^{5/2})$. Its first radial derivative is $x/r$ and its second is $-1/(r^2x)$. The limiting normal has vertical component $-1/C\ne0$, so any smooth embedded boundary extension at the helix would still be a local height graph. The unbounded second derivative excludes even a $C^2$ extension there.
- Height on the interior is a submersion since $\partial_u z=a$. The metric gradient of height has parameter velocities $\dot u=a/C^2$, $\dot v=\sin v/C^2$. For initial data $(u_0,v_0)$ at time zero, $u=u_0+at/C^2$ and $\tan(v/2)=\tan(v_0/2)e^{t/C^2}$. The maximal time interval on the sheet is $(-\infty,-C^2\log\tan(v_0/2))$: the forward limit is on $L$, so this gradient field on the open surface is incomplete even though the parameter equations continue past the rim.

## Depends on

- [Recovering shape from the metric and second form](metric-recovery.md)
- [Curvature of regular parallel sheets](parallel-sheets.md)
- [Riemannian gradient](../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26, 2025 final, Exercise III](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=379), pp. 379–380, and [worked calculations](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=434), pp. 434–440: interior embedding, forms and area, height gradient, principal values and local regular offsets. Part (2e) asks for smoothness with boundary after adjoining the rim. The radial height calculation above gives the opposite conclusion: its second derivative diverges and the limiting tangent plane is nonvertical. The offset curvature in (8) follows by substituting the two signed principal values in the parallel-sheet formula.
