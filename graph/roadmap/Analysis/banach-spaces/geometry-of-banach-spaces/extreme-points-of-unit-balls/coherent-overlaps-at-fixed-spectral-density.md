# Coherent overlaps at fixed spectral density

Take the simple-spectrum model of a bounded self-adjoint operator: multiplication by the energy coordinate on $L^2(\mu)$, where $\mu$ is a compactly supported Borel probability on the real line. Prescribe a state law $w\,d\mu$ with $w\ge0$ and $\int w\,d\mu=1$. Fix $k\ge1$ probes $g_j\in L^2(\mu)$. The data to be synthesized are the **complex** overlaps $\langle g_j,x\rangle$, with inner products linear in the second argument. The pointwise magnitude $|x|=\sqrt w$ is fixed; only its phase is adjustable. Set

$$v(t)=\sqrt{w(t)}(\overline{g_1(t)},\ldots,\overline{g_k(t)})\in\mathbb C^k,\qquad L(f)=\int v f\,d\mu.$$

Write $R=\{L(f):|f|=1\text{ a.e.}\}$ and $K=\{L(f):|f|\le1\text{ a.e.}\}$ for the genuine and relaxed overlap ranges. The relaxed $f$ is merely a convenient variable: $\sqrt w f$ need not retain the prescribed law. Write $u_i=\mu(\{t_i\})v(t_i)$ at the distinct atoms, and $\mu_0$ for the nonatomic part. For a vector $u$, let $\mathbb T u=\{\zeta u:|\zeta|=1\}$. Then

$$R=K_0+\sum_i\mathbb T u_i,\qquad K_0=\left\{\int vf\,d\mu_0:|f|\le1\right\}.$$

The sum here consists of all independent choices of one point per circle, not their convex hull. It converges absolutely, and both $K_0$ and $R$ are compact. Replacing the circles by closed disks gives $K$. Equivalently, $K=\operatorname{conv}R=(R+R)/2$, and

$$z\in K\quad\Longleftrightarrow\quad \operatorname{Re}(a^*z)\le\int|a^*v(t)|\,d\mu(t)\quad\text{for every }a\in\mathbb C^k.$$

For any $z\in K$, at most $k$ atoms need a phase of modulus less than one in a relaxed representation; their columns $u_i$ may be taken complex-linearly independent. Thus one can realize $z$ with the original state law by adding one probe-invisible spectral direction at each of at most $k$ atoms. The sites may depend on $z$. With no enlargement, the Euclidean Hausdorff distance from $R$ to $K$ is bounded by the square root of the sum of the $k$ largest squared norms $\|u_i\|^2$ (pad with zeros). Both the dimension cost and the distance bound are sharp.

## Depends on

- [Scalar spectral measure of a vector](../../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): in the given cyclic multiplication model the projection for a Borel set multiplies by its indicator, so the law of $x$ has density $|x|^2$. Every admissible state is $\sqrt w f$ for a measurable unit phase $f$ (choose any phase on $w=0$). Each entry of $v$ is integrable by Cauchy–Schwarz, hence $\sum_i\|u_i\|<\infty$.

## Proof depends on

- [Krein–Milman theorem](../../duality-and-weak-topologies/krein-milman.md): use the weak-star topology on $L^\infty(\mu)=(L^1(\mu))^*$, viewing the complex space as real when taking extreme points. The closed unit ball is compact by Banach–Alaoglu. Its map $L$ is continuous into finite-dimensional $\mathbb C^k$ because its coordinates pair against integrable functions. Consequently $K$ is compact convex, and for every target $z\in K$ the nonempty fiber of the ball cut out by $L(f)=z$ is compact convex. Krein–Milman gives an extreme point $f$ of that fiber.

**Where an extreme point can have slack.** If $|f|<1$ on a nonatomic set of positive measure then for some $\delta>0$ it is at most $1-\delta$ on a nonatomic set of positive measure. Split this set into $k+1$ disjoint parts of positive measure. Their $k+1$ vector integrals of $v$ satisfy a nontrivial *complex* linear dependence. A step function taking the dependence coefficients on the parts and zero elsewhere is nonzero modulo null sets and lies in the kernel of $L$. Scale it to have supremum norm at most $\delta$. Adding and subtracting it gives two different ball elements in the same fiber with midpoint $f$, a contradiction. Hence the nonatomic part of an extreme representation has unit modulus.

Any finite dependent selection of columns at slack atoms gives the same contradiction using perturbations supported on those atoms: take the minimum of their finitely many positive slacks for the scaling. In particular zero columns cannot occur among slack atoms of an extreme representation. The entire set of its slack columns is therefore independent, so its cardinality is at most $k$, not merely the real output dimension $2k$. Conversely, a fiber element of unit modulus off such a set of independent atomic columns is extreme: in a midpoint representation its two endpoints agree with it wherever it lies on the unit circle, by strict convexity of the planar disk; the remaining differences have zero column sum and independence forces them all to vanish.

Apply the nonatomic argument to $\mu_0$ alone, including the trivial zero-measure case. Every point of its relaxed image $K_0$ is obtained with a genuine phase there. The atomic choices are independent of this part, giving the exact sum formula. The phase choices at countably many atoms stay measurable, and their image is compact: the map from the product of unit circles to their vector sum is continuous by uniform convergence of the tails. The same split with unit disks gives $K$. Its support function is as stated, since maximizing $\operatorname{Re}((a^*v)f)$ pointwise chooses $f=\overline{a^*v}/|a^*v|$ when nonzero and one otherwise. Separation by real linear functionals on $\mathbb C^k$ proves the converse inequalities. The identical support formula with $\mu_0$ specifies $K_0$ without referring to masks.

**Two masks and extra directions.** In fact every disk-valued $f$ is the pointwise midpoint of two measurable unit phases. Use $f_\pm=f\pm i e\sqrt{1-|f|^2}$, where $e=f/|f|$ off the zero set and $e=1$ on it. Applying $L$ gives $K\subseteq(R+R)/2$ and the reverse inclusion follows from convexity. This proves the ordinary convex-hull assertion without a closure. In this midpoint operation each of the two states separately has the prescribed law; a relaxed mask is not being interpreted as a smaller admissible state.

For a single target take the extreme representation above. Leave the state unchanged off the slack atoms. At each such atom replace the scalar fiber by $\mathbb C^2$ at the same energy, extend each probe by zero in the new coordinate, and give the state the value $\sqrt{w(t_i)}(f(t_i),\sqrt{1-|f(t_i)|^2})$. With the same atomic mass in the fiber norm its squared norm density is now exactly $w(t_i)$ and its measured coordinates are unchanged. This is a statement about additional vector directions inside eigenspaces, not a claim that a scalar phase multiplier on the original state reaches the new directions.

**Error of rounding back to the original space.** If $J$ is the slack set of the extreme representation, independently replace each $f(t_i)$, $i\in J$, by one of the above two unit phases with probabilities $1/2,1/2$. The vector errors have zero means and are independent. Expanding the Euclidean squared norm cancels all cross terms in expectation and gives

$$ \mathbb E\|L(f_{\rm rounded})-z\|^2=\sum_{i\in J}(1-|f(t_i)|^2)\|u_i\|^2.$$

Some genuine output has squared error at most that number. Since $R\subseteq K$ and $|J|\le k$, taking the worst $z$ yields the announced Hausdorff bound, zero for purely nonatomic data. For sharpness put probability $1/k$ at each of $k$ distinct atoms and take $w=1$, $g_j=\sqrt{k}\,\mathbf1_{\{t_j\}}$. The probes are orthonormal. The overlap coordinates in $R$ have magnitudes $1/\sqrt{k}$ independently and $K$ is the product of the corresponding disks. Zero belongs to $K$ but lies at distance exactly one from $R$, the square root of the sum of the squared column norms. To realize zero while keeping the state law, the state must retain positive mass at *every* atom yet have first fiber coordinate zero there. Thus each of the $k$ original one-dimensional fibers needs an extra direction; a new direction at any other energy cannot supply that missing mass.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, and (3.37)–(3.38), printed p. 106, for the spectral law and cyclic multiplication model. The joint overlap range, the atomic slack and dimension bounds, and the rounding estimate with sharp example are deductions here.
