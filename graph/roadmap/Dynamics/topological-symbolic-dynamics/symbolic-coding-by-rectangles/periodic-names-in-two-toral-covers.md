# Periodic names in two toral covers

Two codings of hyperbolic automorphisms of the two-torus $\mathbb T^2$ by large rectangles name some periodic points more than once.

**Three rectangles for $A=\begin{pmatrix}1&1\\1&0\end{pmatrix}$.** Let $f=f_A$ be the induced automorphism of $\mathbb T^2$ and $\gamma=(1+\sqrt5)/2$. There is a Markov partition of $\mathbb T^2$ into three closed rectangles $R_1,R_2,R_3$, bounded by pieces of the stable and unstable manifolds of the origin, with disjoint interiors. Its transition matrix, with $t_{ij}=1$ exactly when $f(\mathring R_i)\cap\mathring R_j\ne\emptyset$, is

$$t=\begin{pmatrix}0&1&0\\1&0&1\\1&1&0\end{pmatrix},$$

with eigenvalues $-1$, $\gamma$ and $-1/\gamma$. The subshift $(\Sigma_t,\sigma_t)$ is semi-conjugated to $(\mathbb T^2,f)$ by a continuous surjection $\pi:\Sigma_t\to\mathbb T^2$. The periodic points of the two systems correspond bijectively, except for the fixed point $0$ of $f$. Its preimage under $\pi$ is the union of two periodic orbits of period $2$: the sequences alternating $1$ and $2$, and those alternating $3$ and $2$. For every $n\ge1$,

$$\operatorname{card}\operatorname{Fix}(f^n)=\lvert\det(I_2-A^n)\rvert=(\gamma^n-1)\Bigl(1-\bigl(-\tfrac1\gamma\bigr)^n\Bigr),\qquad \operatorname{card}\operatorname{Fix}(f^n)-1=\operatorname{card}\operatorname{Fix}(\sigma_t^n)-2(-1)^n-2.$$

The Artin–Mazur zeta functions $\zeta_h(z)=\exp\bigl(\sum_{n\ge1}\operatorname{card}\operatorname{Fix}(h^n)\,z^n/n\bigr)$ are

$$\zeta_{\sigma_t}(z)=\frac{\gamma}{(1-\gamma z)(\gamma+z)(1+z)},\qquad \zeta_f(z)=\frac{\gamma(1+z)(1-z)}{(1-\gamma z)(\gamma+z)}.$$

**Five rectangles for $M=\begin{pmatrix}2&1\\1&1\end{pmatrix}$.** Benoist and Paulin cut $\mathbb T^2$ into two rectangles $S_0,S_1$ with sides parallel to the stable and unstable lines and on their projections, and take for $R_1,\dots,R_5$ the connected components of the sets $f_M^{-1}(\mathring S_i)\cap\mathring S_j$. These rectangles are not small. They satisfy a modified Markov condition: if $x\in\mathring R_\alpha$ and $f_M(x)\in\mathring R_\beta$, then $f_M(W^s_{R_\alpha}(x))=W^s_{R_\beta}(f_M(x))\cap f_M(R_\alpha)$ and $W^u_{R_\beta}(f_M(x))=f_M(W^u_{R_\alpha}(x))\cap R_\beta$. With their numbering, the incidence matrix is

$$A'=\begin{pmatrix}1&1&1&0&0\\1&1&1&0&0\\0&0&0&1&1\\1&1&1&0&0\\0&0&0&1&1\end{pmatrix}.$$

For such a cover, the associated subshift of finite type still codes $f_M$ as in the theorem for small Markov partitions: each sequence determines one point, the coding is a continuous surjective semi-conjugacy, and multiply named points are null for every invariant ergodic measure of full support. The number of points of $\mathbb T^2$ fixed by $f_M^n$ is $k^{2n}+k^{-2n}-2$, where $k$ is the golden ratio.

## Expansion

Derived here, not stated by the cited sources: explicit lifted boxes and deck vectors for both covers, compatible open windows instead of intersections of closed letters, the fibre above the origin for the five-rectangle cover, the periodic and primitive orbit counts of its shift, the two zeta functions for $M$, and a comparison with the horseshoe of the same exercise sheet.

A fixed point need not have a fixed name. On the torus $X=\mathbb R^2/\mathbb Z^2$ compare $F(x,y)=(x+y,x)$ with its square $M(x,y)=(2x+y,x+y)$. We use the same letters for the induced automorphisms. In the three-rectangle coding below the four names of the origin come in pairs exchanged by the shift. In the five-rectangle coding for $M$ the origin has three names, each fixed. The difference is visible in arbitrarily small neighbourhoods of the origin, but only if a finite word records a *single compatible visit* to its rectangles.

**The two covers.** Put $\gamma=(1+\sqrt5)/2$ and $r=1/\gamma$. Use plane coordinates $(u,s)=(x+ry,y-rx)$, in which a deck translation by $(k,l)\in\mathbb Z^2$ adds $L(k,l)=(k+rl,l-rk)$. The two multipliers $(D,H)$ on these axes are $(\gamma,-r)$ for $F$, and $(\gamma^2,r^2)$ for $M$. In particular the determinants are respectively $-1$ and $+1$. The following instructions specify closed lifted boxes $I_i\times J_i$; write $R_i$ for the projected box and $V_i$ for the projection of its open interior.

- For $F$, above $s=0$ take $[0,r]\times[0,r]$ (label 1) and $[r,\gamma]\times[0,1-r]$ (label 3). Below it take $[0,1]\times[-r,0]$ (label 2).
- For $M$, start instead with the lower box $[0,\gamma]\times[-r,0]$ and the upper box $[r,\gamma]\times[0,1-r]$. Cut the lower at $u=r,2r$ to give labels 1, 2, 3 from left to right; cut the upper at $u=2r$ to give labels 4, 5. For this construction the two open base sets are the projections of the interiors of the *lifted* boxes, not the interiors of their closed projections: identifying sides can erase a seam. Intersect each open lift with the one-step preimages of all translates of the next open lift; project the resulting components and take their closures. For example, within the lower box the images of the three successive intervals in $u$ are $[0,\gamma]$, $[\gamma,2\gamma]$ and $[2\gamma,\gamma^3]$. After translation these cross respectively the lower, lower and upper boxes.

**Which crossings count?** Lift one step by $(u,s)\mapsto(Du,Hs)-L(k,l)$. In the following list a group of targets uses just one indicated deck vector, in the original integer coordinates.

- For $F$: from 1 go to 2 with $(0,0)$; from 2 go to 1 or 3 with $(0,0)$; from 3 go to 1 with $(1,0)$ or to 2 with $(1,1)$.
- For $M$: from 1 go to any of 1, 2, 3 with $(0,0)$; from 2 or 4 go to any of 1, 2, 3 with $(1,1)$; from 3 or 5 go to 4 or 5 with $(2,1)$.

Here is a finite test of the list. For $L=(b,c)$ keep a translate only if $DI_i$ overlaps $I_j+b$ and $HJ_i$ overlaps $J_j+c$, both in positive length (order the endpoints after multiplication). Any such $L$ satisfies $|b|<5$, $|c|<2$; the inverse coordinate change gives $(k,l)=(b-rc,rb+c)/(1+r^2)$, so it suffices to try integers from $-7$ to $7$. Using $r^2=1-r$ gives exactly the crossings listed. For each, $DI_i$ **contains** $I_j+b$ and $HJ_i$ **lies in** $J_j+c$. For instance, for the two exits from box 3 of $F$, the target intervals in $u$ divide $[1,\gamma^2]$ at $\gamma$. The test with the identity in place of the map gives no interior overlap except a box with itself at zero translation. In either cover the box areas sum to the lattice covolume $1+r^2$; the closed projections cover, since an omitted open set would have positive area.

For $h=F$ or $M$ and a bilateral path $w$ of the corresponding list, form

$$
C_N(w)=\overline{\bigcap_{j=-N}^{N}h^{-j}V_{w_j}}.
$$

The order of operations matters. In the open window the branch of each step is forced. Choose $s$ freely in the first open box and $u$ in the last; transport them forward and backward, respectively, along those branches. The two inclusions keep all intermediate coordinates interior. Conversely every realisation arises this way. In the central lift the two lengths are $D^{-N}|I_{w_N}|$ and $|H|^N|J_{w_{-N}}|$. The projected closures thus nest with diameters tending uniformly to zero. Their common point defines a continuous decoder on the entire path shift; reindexing gives equivariance. The dense set of points whose orbits avoid all sides has interior itineraries, so the compact image is all of $X$.

In contrast, take the $F$-orbit of $(1/2,0)$: its successive interior labels are 2, 3, 1, and all three *closed* rectangles contain the origin. For $M$, the orbit of $(2/5,-1/5)$ alternates with $(3/5,1/5)$ modulo the lattice, in the interiors of 1 and 2; both closed rectangles also contain the origin. In each case intersecting the individual closed-letter preimages leaves **two distinct points even at infinite time**. The small-diameter rectangle theorem does not justify that intersection here. Benoist and Paulin's Exercise E.12.66, if read with the smallness in their definition of rectangle, retains a small-mesh hypothesis; §12.3 explicitly drops it for the picture. It is the compatible-window calculation that decodes these large boxes.

**The fibre above zero.** Every side projects into the stable or unstable line through zero: its fixed coordinate is a coordinate of a deck vector (including $2r$, from $(0,2)$). The two lines are invariant, and along each line one time direction converges to zero. A periodic point with this limit must itself be zero. Any other periodic point therefore avoids every iterated side. Its letters are forced, and equivariance in both directions gives a name of the same least period.

Near zero, lift a displacement to the chart with signs taken in the order $(u,s)$. For $F$, the sectors $++,+-,-+,--$ read respectively 1, 2, 2, 3: the first two use the lattice lift at $(0,0)$, the third at $(1,0)$ and the last at $(1,1)$, in ordinary coordinates. Only the stable sign flips. For $M$ the same sectors read 2, 1, 2, 5: the lift at $(1,0)$ lies inside the bottom edge of box 2, so both sectors on its upper side have the same label. Neither sign flips. To see that sectors account for *all* names, fix a finite window. If its closure contains zero, choose interior realisations arbitrarily close to zero off the two axes. For this fixed window all their iterates can be kept in the chart, so at least one of the four initial sectors gives its entire word. Conversely any such sector supplies arbitrarily small realisations of its word. The sets of possible initial sectors decrease with the window inside a set of size four; if every window works, one sector works for them all. This excludes even aperiodic extra names. Thus for $F$ the fibre consists of the two phases each of the alternations $12$ and $23$; for $M$ it consists of the constant words 1, 2 and 5. This classifies fibres over **periodic** targets, not all fibres away from zero.

**What the names count.** Write $N_h(n)=\#\mathrm{Fix}(h^n)$ for $n\ge1$, and use the same convention for shifts. Away from the exceptional fibre the fixed points match. For $F$ the shift-minus-torus difference is $4\mathbf1_{2\mid n}-1=1+2(-1)^n$; for $M$ it is always $2$. In terms of primitive *orbits*, the first coding removes one fixed orbit and inserts two orbits of length two; the second inserts two fixed orbits. In particular the second shift is not the time-square of the first (three fixed words rather than four), nor an overlapping two-block recoding of the first (which would retain its zero fixed words).

For the unsigned Artin–Mazur series put $\zeta_h(z)=\exp(\sum_{n\ge1}N_h(n)z^n/n)$, formally over the rationals. An orbit of length $d$ contributes a factor $(1-z^d)^{-1}$. The two shift-to-torus ratios are consequently $(1-z)/(1-z^2)^2$ and $(1-z)^{-2}$, respectively. The individual functions, in **torus, shift** order, are

$$
\frac{1-z^2}{1-z-z^2},\quad \frac{1}{(1+z)(1-z-z^2)};\qquad
\frac{(1-z)^2}{1-3z+z^2},\quad \frac{1}{1-3z+z^2}.
$$

For another way to see the two different zeta denominators, let $T$ and $E$ be the zero-one adjacency matrices of the three- and five-label lists. Marking the starting letter identifies the words fixed at time $n$ with the closed walks counted by the trace. One can do the counts without diagonalising a transition matrix. Direct multiplication gives $T^3=2T+I$. Thus the traces of successive powers satisfy the same third-order recurrence as $\gamma^n+(-r)^n+(-1)^n$: the three bases are roots of $t^3-2t-1$. Both sequences begin with $3,0,4$ at $n=0,1,2$, so they agree throughout. For $E$, regard the five labels as arrows between the two original boxes: in lower, upper order, the multiplicities are the rows $(2,1)$ and $(1,1)$. Two arrows concatenate precisely when the end of the first is the start of the second. If $P$ records arrow ends (arrows by boxes) and $Q$ arrow starts (boxes by arrows), then $E=PQ$ and $QP=M$. For $n\ge1$, moving the first factor of $P(QP)^{n-1}Q$ around the trace gives $\operatorname{tr}(E^n)=\operatorname{tr}(M^n)$; at $n=0$ the matrix sizes differ. Directly, $M^2=3M-I$, so the latter traces start at $2,3$ and obey the recurrence with characteristic polynomial $t^2-3t+1$. They equal $\gamma^{2n}+r^{2n}$.

On the torus the fixed classes are the kernel modulo the lattice of $I-h^n$. Multiplication by this nonsingular matrix identifies that kernel with the lattice quotient by its image on integer vectors. In Smith normal form the index is the product of the absolute diagonal entries, hence the count is $|\det(I-h^n)|$. For $F$ this gives $(\gamma^n-1)(1-(-r)^n)$; for $M$ it gives $\gamma^{2n}+r^{2n}-2$. Substitution in the formal logarithm gives the functions above. A signed Lefschetz count would retain the determinant's negative sign and would not give this unsigned zeta.

As a contrast, the two closed outer-third strips in the TD horseshoe are separated by a gap: on its maximal invariant middle-thirds Cantor product each word determines one point by shrinking in past and future, and each point belongs to just one strip at each time. This conjugacy has no correction: the count there is $2^n$, not a count for a map on the entire plane.

### What a good expansion contains

- Construct the continuous factors for the indicated three and five rectangles by compatible open windows; exhibit the realised periodic words for which intersecting closed letters fails.
- Determine the entire shift action on the fibre above zero from the four sectors, and prove uniqueness with preservation of least period over every other periodic target.
- Compare fixed counts for each positive iterate and primitive orbit counts for each least period; distinguish the five-state shift from a recoding or time-square of the three-state shift.
- Compute the two unsigned zeta corrections and the individual zeta functions, using the lengths of exceptional orbits and the lattice and closed-word counts.

## Depends on

- [The torus as a product of circles](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [The bilateral full shift](../full-shift-and-cellular-automata/full-shift-space.md)
- [The unit shift](../full-shift-and-cellular-automata/unit-shift.md)
- [Subshifts specified by finite constraints](../decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Proof depends on

- [Baire's theorem](../../../Topology/general-topology/baire-category-theorem.md)
- [Smith normal form for a sublattice](../../../LinearAlgebra/eigenvalues-and-canonical-forms/smith-normal-form/exists-smith-normal-form-dvd-chain.md)

## Sources

- Université Paris-Saclay (Orsay), *Dynamical Systems 2026*, [TD 3: Hyperbolic maps, symbolic dynamics and zeta-functions](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD03_2026.pdf), exercises 1 and 2, p. 1, with [solutions](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD03_2026_corr.pdf), pp. 1–4: the three-rectangle coding for $A$, its transition matrix and eigenvalues, the semi-conjugacy, the periodic points, the fibre above $0$ and the two zeta functions (pp. 1–2), and the horseshoe (pp. 2–4).
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §12.3, pp. 135–138, for the five rectangles, the modified condition and the incidence matrix (p. 138); exercises E.12.66 and E.12.67, p. 142, for the coding under the modified condition and the count of fixed points of $f_M^n$.
