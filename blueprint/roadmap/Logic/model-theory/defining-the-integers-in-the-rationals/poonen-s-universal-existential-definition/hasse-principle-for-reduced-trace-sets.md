# Hasse principle for the reduced-trace sets

Let $a, b \in \mathbb{Q}^\times$ with $a > 0$ or $b > 0$. Then

$$S_{a,b} = \mathbb{Q} \cap \bigcap_p S_{a,b}(\mathbb{Q}_p),$$

the intersection running over all primes $p$, with $\mathbb{Q} \subseteq \mathbb{Q}_p$.

This is Poonen's Lemma 2.2, which he proves as a special case of the Hasse principle for rational
numbers represented by quadratic forms. In detail, the inclusion $\subseteq$ is clear. Over
$K = \mathbb{Q}$ or $K = \mathbb{Q}_p$, putting $x_1 = s/2$ shows that $s \in K$ is a reduced trace of
an element of reduced norm $1$ if and only if the ternary form
$f = a X^2 + b Y^2 - ab Z^2$ represents $c = s^2/4 - 1$ over $K$, where for $c = 0$, that is
$s = \pm 2$, the element $x = s/2$ itself has reduced norm $1$. So let
$s \in \mathbb{Q} \cap \bigcap_p S_{a,b}(\mathbb{Q}_p)$ with $c \neq 0$. The form $f$ is
nondegenerate, since $a, b \neq 0$, and it represents $c$ over every $\mathbb{Q}_p$. It also
represents $c$ over $\mathbb{R}$: since $a > 0$ or $b > 0$, its coefficients $a$, $b$, $-ab$ include
a positive and a negative one (if $a, b > 0$ then $-ab < 0$; otherwise $a$ and $b$ have opposite
signs), and a diagonal real form with coefficients of both signs takes every nonzero real value. By
the Hasse principle, $f$ represents $c$ over $\mathbb{Q}$, so $s \in S_{a,b}$.

## Expansion

Statement prerequisites:

- [The reduced-trace sets $S_{a,b}$](reduced-trace-sets.md)

Proof prerequisites:

- [Hasse–Minkowski theorem for representations of rationals](../../../../NumberTheory/quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-for-representations.md), applied to $a X^2 + b Y^2 - ab Z^2$ and $s^2/4 - 1$

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: Lemma 2.2
  and its proof, p. 3, citing J.-P. Serre, *A course in arithmetic*, p. 43, Corollary 1.
