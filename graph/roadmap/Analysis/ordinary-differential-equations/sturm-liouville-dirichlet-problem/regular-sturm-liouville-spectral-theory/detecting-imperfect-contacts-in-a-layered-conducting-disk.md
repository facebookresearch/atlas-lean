# Detecting imperfect contacts in a layered conducting disk

In a disk of known radius $R$, suppose there are finitely many concentric regions with positive constant isotropic conductivities. At each interior interface $r=b$ impose the following **model hypothesis**, with the derivative taken in the increasing-radius direction on both sides:

$$ j=\sigma_{\rm in}\partial_r u_{\rm in}=\sigma_{\rm out}\partial_r u_{\rm out},\qquad u_{\rm out}-u_{\rm in}=\beta j,\qquad 0\le\beta<\infty.$$

Thus $\beta$ is a contact resistance for flux **per unit length**, not for total current around the circle. In each region $\operatorname{div}(\sigma\nabla u)=0$; the core solution is regular at zero. At the outside prescribe $u(R,\theta)=\cos(n\theta)$, with no additional outer resistance. For each measured positive integer $n$ record the outward flux coefficient $\lambda_n$ multiplying the same cosine. Use the normalized reading $Y_R(n)=R\lambda_n/n$. The conductivities, resistances, interior radii and number of regions are unknown.

On **any unbounded set of labeled angular indices**, exact readings recover the whole reduced disk. A fictitious interface (the same material with zero resistance) is removed; a positive resistance between identical materials is *not* fictitious. The distinction comes from the reciprocal admittance, which separates a term linear in $n$ from the material response.

More precisely, compare two different reduced disks with the same outer material. Let $b$ be the outermost radius at which they first differ when read inwards: the contact type or value differs, or the material immediately inside differs. At a radius absent in one disk use zero resistance and continued material for that disk. Let $q$ be the number of **common positive** contacts strictly outside $b$. There is a nonzero real constant $C$ such that, as $n\to\infty$,

$$Y_R^{(1)}(n)-Y_R^{(2)}(n)=C(b/R)^{2n}n^{-2q-s}(1+o(1)).$$

The local exponent $s$ is zero for a perfect contact versus a positive one, or for different materials behind two perfect contacts; it is one for unequal strictly positive resistances, and two for different materials behind the same strictly positive resistance. Thus the $2n$th root of the absolute difference gives the depth ratio even when common resistive contacts suppress it by additional powers of $n$. Different outer materials instead have a nonzero limiting difference. These are exact asymptotics for comparison of two fixed disks, not uniform noise bounds.

## Depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](../../../partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/conductivity-equation-dirichlet-problem.md): the conductivity equation $\operatorname{div}(\sigma\nabla u)=0$, imposed here in each region separately.
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the gradient $\nabla u$.
- [Normal Derivative](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): the radial flux $\sigma\partial_r u$ at each interface and at $r=R$.
- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](../../../partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/dirichlet-to-neumann-map.md): the reading $\lambda_n$ is the voltage-to-flux response on the mode $\cos(n\theta)$, here for the transmission problem above.

## Proof depends on

- [Regular Sturm–Liouville equation](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md): on a closed shell away from zero the separated radial equation is $-(r\sigma v')'=-n^2(\sigma/r)v$. The state consists of the potential and its weighted derivative. This is regular within a shell, not a globally regular, continuous-potential problem through the contact interfaces or at the origin. The transmission law above replaces global continuity of the state.
- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): apply the energy identity region by region. On each interface the two outward normals are opposite, so moving the interface terms to the energy side adds $\int (u_{\rm out}-u_{\rm in})j\,ds=\int\beta j^2\,ds$. The outer boundary work is therefore the sum of nonnegative bulk Dirichlet energies and nonnegative contact energies. With zero outer data every region is constant and zero flux enforces zero jumps; hence the solution is unique. One must not apply a single continuous-potential weak formulation across a positive resistance. Existence of each excited mode follows from the explicit construction next.

**Forward transfer.** For an interior subdisk let $Y$ be its normalized admittance at $b$: radial flux there is $(n/b)Y$ times the interior radial amplitude. The regular core has $Y=\sigma_{\rm core}$ since its radial mode is proportional to $r^n$. The exterior-side amplitude at the contact is the interior one multiplied by $1+n cY$, where $c=\beta/b$. Thus the exterior-side admittance is

$$ B=\frac{Y}{1+n cY},\qquad B^{-1}=Y^{-1}+nc.$$

Let $k$ be the conductivity of the shell $b<r<d$ and $e=(b/d)^{2n}$. Its radial mode is $A(r/b)^n+D(b/r)^n$; the ratio of its scaled flux to its amplitude at $b$ is $k(A-D)/(A+D)=B$. For positive $Y$ we have $B>0$, so choosing positive initial amplitude makes $A>0$ and $|D|<A$. The shell stays positive and its outer amplitude can be normalized as prescribed. The outer admittance is

$$ Y_d=\mathcal T_{k,e}(B)=k\frac{k(1-e)+(1+e)B}{k(1+e)+(1-e)B},\qquad \frac{k-Y_d}{k+Y_d}=e\frac{k-B}{k+B}.$$

This gives positive readings at every stage, constructs the mode satisfying all conditions, and shows $Y_d=k+O((b/d)^{2n})$ on a shell of positive thickness (the reflection fraction has absolute value below one). In a homogeneous core $Y_d=k$ exactly.

**Reconstructing the contact and the next subdisk.** Start at $d=R$. The outer $k$ is the limit of $Y_d$ on the measured modes. Put $D_n=(k-Y_d(n))/(k+Y_d(n))$. Stop if all these $D_n$ vanish. Otherwise

$$ b=d\lim |D_n|^{1/(2n)},\qquad z_n=(d/b)^{2n}D_n,\qquad B_n=k(1-z_n)/(1+z_n).$$

To justify both the radius and the stopping test, the inner admittance tends to the immediate inner material $k_->0$. For $c>0$ one has $B_n\to0$, so the reflection fraction tends to one; for $c=0$ it tends to $(k-k_-)/(k+k_-)$, nonzero at a reduced perfect interface. Hence the radius limit holds along any unbounded set of measured indices. The normalized readings $Y_d(n)$ are positive, but individual deviations $D_n$ may vanish; a zero at one mode is not the stopping test. Only the core can have all its measured deviations zero in a reduced stack. At a positive contact, the leading reflection, unlike one at a perfect interface, does **not** encode the inner material contrast. Instead form

$$c=\lim \frac{1}{n B_n},\qquad \beta=bc,\qquad Y_b(n)=(B_n^{-1}-nc)^{-1}.$$

The bounded inner reciprocal and the exact contact law prove these identities, including the case $c=0$. Iterate on the same mode set. A positive contact remains observable even when $k=k_-$, whereas inserting or deleting a zero-resistance interface within a constant medium changes no solution. These facts determine every genuine interface radius and its contact resistance, including a positive resistance between identical materials. Only insertion of fictitious interfaces and arbitrary pointwise assignments of the bulk conductivity on the interface circles are immaterial; the one-sided traces and their jump law are not discarded.

**Range test.** At every stage require positive finite readings and a positive finite material limit. At a nonconstant stage require all the indicated limits to exist with $0<b<d$, $|z_n|<1$ on every supplied index, $c$ finite and nonnegative, and $B_n^{-1}-nc>0$ there. Require termination after finitely many genuine interfaces at a positive constant sequence; if a recovered contact is perfect require the two neighboring recovered materials to differ. Finally propagate the recovered core and contacts outwards and check the supplied readings on every measured mode. These tests cover a constant initial record as well. Necessity was shown above; conversely the reconstructed finite configuration solves the explicit forward problem and gives the tested data. Merely having permissible leading limits is not a consistency check on arbitrary low modes.

**First difference between two stacks.** At the first differing radius, use the increasing-radius load on its outer side. The two interior admittances $Y_i$ tend to their positive inner conductivities $k_i$ with exponentially small errors, or are identical to those constants in a core. This also holds at an artificially inserted matching radius. If both contacts are perfect and $k_1\ne k_2$, the two outer-side loads have difference tending to $k_1-k_2$. If just one contact is positive, its load tends to zero and the other tends to a positive material value. If $c_1,c_2$ are positive and unequal, $n(B_1-B_2)\to c_1^{-1}-c_2^{-1}$. Finally, if $c_1=c_2=c>0$ and $k_1\ne k_2$, then

$$ B_1-B_2=\frac{Y_1-Y_2}{(1+ncY_1)(1+ncY_2)},\qquad n^2(B_1-B_2)\to\frac{k_1-k_2}{c^2 k_1 k_2}.$$

All four limits have nonzero leading coefficients. Because both stacks are reduced, these cases exhaust the first disagreement: if an interface exists on only one side, the other's inserted zero contact with unchanged material is a legitimate comparison. At a *common* contact further out the same difference identity multiplies the incoming difference by one for a perfect contact, and by $(c^2 k_-^2 n^2)^{-1}(1+o(1))$ for a positive one, since the two immediate inner material limits there agree.

Across each common homogeneous shell the exact fractional linear transfer gives

$$\mathcal T_{k,e}(B_1)-\mathcal T_{k,e}(B_2)=\frac{4k^2e(B_1-B_2)}{[k(1+e)+(1-e)B_1][k(1+e)+(1-e)B_2]}.$$

Its denominators tend to strictly positive finite limits even when a load vanishes. Thus the multiplier is $e$ times a factor with positive finite limit. Multiplying over the finitely many shells from $b$ to $R$ telescopes their radius factors to $(b/R)^{2n}$; the common positive contacts contribute $n^{-2q}$, and the first unequal load contributes $n^{-s}$. No leading coefficient can cancel in this product. This proves the stated asymptotic, including the contact-only interface and a material difference screened by identical contact resistances.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=236), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.1), (6.4.3)–(6.4.10), printed pp. 226–227, and the annulus remark on printed p. 228, for polar separation, the two radial powers and the regular core. The resistive transmission law is a model hypothesis; its inverse, the mismatch asymptotics and the range check are deductions here.
