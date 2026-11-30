# Mutually erasable patterns

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $X \subseteq A^G$ and $Y \subseteq B^G$ subshifts,
and $\tau \colon X \to Y$ a [cellular automaton](cellular-automata-on-groups.md). Let $\Omega \subseteq G$ be
finite and $p_1, p_2 \in X_\Omega$ two [patterns](finite-patterns-and-cylinders.md) with support $\Omega$ that
appear in $X$. They are *mutually erasable* (ME) for $\tau$ if

1. the set $X_{p_1, p_2} = \{(x_1, x_2) \in X \times X : x_1|_\Omega = p_1,\ x_2|_\Omega = p_2,\ x_1|_{G \setminus \Omega} = x_2|_{G \setminus \Omega}\}$ is nonempty, and
2. $\tau(x_1) = \tau(x_2)$ for every $(x_1, x_2) \in X_{p_1, p_2}$.

If $p_1$ and $p_2$ are ME, so are $gp_1$ and $gp_2$ for every $g \in G$. For the majority-vote automaton on
$\{0, 1\}^{\mathbb{Z}}$ ($\tau(x)(n) = 1$ exactly when $x(n - 1) + x(n) + x(n + 1) \ge 2$), the words $00000$ and
$00100$ on the support $\{0, 1, 2, 3, 4\}$ are ME; the words $000$ and $010$ on $\{0, 1, 2\}$ are not, as the
extensions with $x(3) = 1$ show.

Being ME is reflexive and symmetric on $X_\Omega$, and it is transitive when $X = A^G$: given
$(y_1, y_3) \in X_{p_1, p_3}$, the configuration $y_2$ equal to $p_2$ on $\Omega$ and to $y_1$ off $\Omega$ links
them through $X_{p_1, p_2}$ and $X_{p_2, p_3}$. On a proper subshift transitivity can fail because
$X_{p_1, p_3}$ can be empty. Take $G = \mathbb{Z}$, $A = \{a, b, c, 0, 1\}$, and let $X$ consist of the shifts of
the four configurations equal to $a$ or $b$ at $0$ and to $0$ elsewhere, or to $b$ or $c$ at $0$ and to $1$
elsewhere, together with the constant configurations $0$ and $1$. Take $B = \{e, 0, 1\}$ and $Y = B^{\mathbb Z}$;
let $\tau \colon X \to Y$ have memory set $\{0\}$ and send $a, b, c$ to $e$ and fix $0$ and $1$. With $\Omega = \{0\}$, the letters $a, b$ are ME and so are
$b, c$, but $a, c$ are not, since no configuration with $a$ at $0$ agrees off $0$ with one with $c$ at $0$.

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)
- [Finite patterns and cylinders over a group](finite-patterns-and-cylinders.md)

## Proof depends on

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.5 (the definition of mutually erasable patterns by (MEP-1) and (MEP-2), and the remarks after it; Example 3.17). The example there gives the support as $\{0, 1, 2\}$ for the five-letter words, where $\{0, 1, 2, 3, 4\}$ is meant, and calls being ME an equivalence relation on $X_\Omega$, which holds for the full shift but not on every subshift.
