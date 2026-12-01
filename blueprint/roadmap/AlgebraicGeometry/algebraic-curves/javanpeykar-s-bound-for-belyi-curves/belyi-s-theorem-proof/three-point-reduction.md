# Moving finitely many rational points to $0$, $1$ and $\infty$

Let $T$ be a finite subset of $\mathbb{P}^1(\mathbb{Q}) = \mathbb{Q} \cup \{\infty\}$, and let
$\overline{\mathbb{Q}}$ be an algebraic closure of $\mathbb{Q}$. Then there is a rational function
$q \in \mathbb{Q}(z)$ such that:

1. $q(T) \subset \{0, 1, \infty\}$;
2. the same $q$ has all its geometric critical values in $\{0, 1, \infty\}$: the finite morphism
   $q \colon \mathbb{P}^1_{\overline{\mathbb{Q}}} \to \mathbb{P}^1_{\overline{\mathbb{Q}}}$ is
   unramified over $\mathbb{P}^1_{\overline{\mathbb{Q}}} \setminus \{0, 1, \infty\}$;
3. $q$ is a composite of fractional linear transformations $z \mapsto \frac{az + b}{cz + d}$ with
   $a, b, c, d \in \mathbb{Q}$ and $ad - bc \ne 0$, and of [polynomials](../belyi-polynomial.md)
   $q_1 = c_{m,n} \, z^m (1 - z)^n$ with $m, n \ge 1$ and
   $c_{m,n} = \frac{(m+n)^{m+n}}{m^m n^n}$.

Clauses 1 and 2 are the conclusion of Köck's Lemma 3.6, which he states for a morphism
$\mathbb{P}^1_{\mathbb{C}} \to \mathbb{P}^1_{\mathbb{C}}$; his proof constructs that morphism as
clause 3 says, and the proof sketch follows it (see Sources). As $q$ has rational coefficients, its
critical points over $\mathbb{C}$ are algebraic, so its critical values over $\mathbb{C}$ are those
over $\overline{\mathbb{Q}}$.

## Depends on

- [The polynomial $c \, z^m (1 - z)^n$ of Köck's Lemma 3.6](../belyi-polynomial.md), for
  the polynomials $q_1$

## Proof depends on

- [Values and derivative of the polynomial $c \, z^m (1 - z)^n$](../belyi-polynomial-spec.md), for
  $q_1(0) = q_1(1) = 0$ and $q_1(\frac{m}{m+n}) = 1$, so that $q_1$ maps $0$, $\frac{m}{m+n}$, $1$
  and $\infty$ onto $\{0, 1, \infty\}$, and for the fact that every zero of $q_1'$ lies in
  $\{0, 1, \frac{m}{m+n}\}$
- [Branch points of a polynomial map of the projective line](branch-points-of-a-polynomial-map.md),
  for the branch points of each $q_1$ over $\overline{\mathbb{Q}}$
- [Branch locus of a composite](../../../schemes-and-morphisms/morphism-restrict-comp.md), for the
  branch points of $q_2 \circ q_1 \circ \varphi$

## Proof sketch

Induction on the number $r$ of elements of $T$:

- if $r \le 3$, $q$ is a fractional linear transformation;
- if $r > 3$, $q = q_2 \circ q_1 \circ \varphi$, where $\varphi$ is a fractional linear
  transformation with $0, 1, \infty \in \varphi(T)$ and a fourth point $\frac{m}{m+n}$ of
  $\varphi(T)$ in the open interval $(0, 1)$, $q_1 = c_{m,n} \, z^m (1 - z)^n$, and $q_2$ is the
  composite given by the induction for the set $q_1(\varphi(T))$, which has fewer than $r$ elements
  and contains $0$, $1$ and $\infty$.

For three distinct points $a, b, c \in \mathbb{P}^1(\mathbb{Q})$, the fractional linear
transformation $z \mapsto \frac{(z - a)(b - c)}{(z - c)(b - a)}$, read with the usual conventions
when one of them is $\infty$, has rational coefficients and sends $a$, $b$, $c$ to $0$, $1$,
$\infty$; this settles $r \le 3$. For $r > 3$, after such a map, $z \mapsto 1/z$ moves a point
greater than $1$ into $(0, 1)$ and $z \mapsto z/(z - 1)$ moves a negative one there; both have
rational coefficients and permute $\{0, 1, \infty\}$. A rational point of $(0, 1)$ is
$\frac{m}{m+n}$ with $m, n \ge 1$. Then $q_1$ sends $0$ and $1$ to $0$, $\frac{m}{m+n}$ to $1$
and $\infty$ to $\infty$, so $q_1(\varphi(T))$ has fewer elements and contains $0$, $1$, $\infty$.

For clause 2, a fractional linear transformation is an automorphism of
$\mathbb{P}^1_{\overline{\mathbb{Q}}}$, so it is unramified everywhere. The zeros of $q_1'$ in
$\overline{\mathbb{Q}}$ are among $0$, $1$ and $\frac{m}{m+n}$, so $q_1$ is unramified over the
complement of $\{\infty, q_1(0), q_1(1), q_1(\frac{m}{m+n})\} = \{0, 1, \infty\}$: its critical
values lie in $\{0, 1, \infty\}$. Since $\operatorname{Crit}(g \circ f) \subseteq \operatorname{Crit}(g) \cup
g(\operatorname{Crit}(f))$, the critical values of $q_2 \circ q_1 \circ \varphi$ lie in
$\operatorname{Crit}(q_2) \cup q_2(\{0, 1, \infty\})$. By induction $\operatorname{Crit}(q_2)
\subseteq \{0, 1, \infty\}$, and $q_2(\{0, 1, \infty\}) \subseteq \{0, 1, \infty\}$ because
$\{0, 1, \infty\} \subseteq q_1(\varphi(T))$; this is Köck's computation
$\operatorname{Crit}(q) = \operatorname{Crit}(q_2) \cup q_2(\operatorname{Crit}(q_1))$.

## Sources

- B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265, <https://www.emis.de/ft/11086>, proof of Lemma 3.6, p. 263 (p. 11 of arXiv:math/0108222v2), whose construction the proof sketch is: "We use
  induction on the number $r$ of elements in $T$. If $r \le 3$, there is a fractional linear
  transformation $q$ with $q(T) \subseteq \{0, 1, \infty\}$. So, let $r > 3$. After composing
  with an appropriate fractional linear transformation, we may assume that $0, 1, \infty \in T$
  and that there is a fourth point in $T$ which lies in the interval between $0$ and $1$, i.e.,
  which is of the form $\frac{m}{m+n}$ where $m, n \in \mathbb{N}$. We now consider the polynomial
  $q_1(z) := \frac{(m+n)^{m+n}}{m^m n^n} z^m (1 - z)^n \in \mathbb{Q}[z]$", and then "the
  induction hypothesis applied to $q_1(T)$" gives $q_2$ and $q := q_2 \circ q_1$.
- Köck's own formulation, over $\mathbb{C}$, is his Lemma 3.6, p. 263: "Let $T$ be a finite subset
  of $\mathbb{Q}$. Then there is a non-constant morphism $q \colon \mathbb{P}^1_{\mathbb{C}} \to
  \mathbb{P}^1_{\mathbb{C}}$ such that $q(T)$ and the critical values of $q$ lie in $\{0, 1,
  \infty\}$". His proof assumes $0, 1, \infty \in T$, and his proof of Theorem 3.3, p. 262, applies
  the lemma to a set containing $\infty$.
- Köck, the same proof, p. 263 (p. 11 of arXiv:math/0108222v2), for clause 2: "the critical values
  of $q_1$ lie in $\{0, 1, \infty\}$ since the derivative $q_1'(z)$ equals $z^{m-1}(1 - z)^{n-1}((m +
  n)z - m)$ up to a constant", and "$\operatorname{Crit}(q) = \operatorname{Crit}(q_2) \cup
  q_2(\operatorname{Crit}(q_1)) = \operatorname{Crit}(q_2) \cup q_2(\{0, 1, \infty\}) \subseteq \{0,
  1, \infty\}$"; with, from his proof of Theorem 3.3, p. 262 (p. 10 of arXiv:math/0108222v2), "for
  any composition $g \circ f$ of morphisms between curves, we obviously have $\operatorname{Crit}(g
  \circ f) = \operatorname{Crit}(g) \cup g(\operatorname{Crit}(f))$". As $\operatorname{Crit}(q_1)$
  is only contained in $\{0, 1, \infty\}$, replacing it by the whole triple in the second step
  gives an inclusion, $q_2(\operatorname{Crit}(q_1)) \subseteq q_2(\{0, 1, \infty\})$, which is all
  the proof sketch uses.
