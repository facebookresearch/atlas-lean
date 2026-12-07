# Semi-flow properties of the transform of an affine process

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md), with $\Phi$ and $\psi$ extended to $\mathcal Q$ by the
[extension lemma](extension-of-the-transform-to-q.md). Then:

1. $\Phi$ maps $\mathcal Q$ into the closed unit disc $\{z \in \mathbb{C} : |z| \le 1\}$;
2. $\psi$ maps $\mathcal Q$ into $\mathcal U$;
3. $\Phi(0, u) = 1$ and $\psi(0, u) = u$ for all $u \in \mathcal U$;
4. if $t, s \ge 0$ and $(t+s, u) \in \mathcal Q$, then $(t, u) \in \mathcal Q$ and $(s, \psi(t, u)) \in \mathcal Q$, and
   $\Phi(t+s, u) = \Phi(t, u)\,\Phi(s, \psi(t, u))$ and $\psi(t+s, u) = \psi(s, \psi(t, u))$;
5. $\Phi$ and $\psi$ are jointly continuous on $\mathcal Q$;
6. with the other arguments fixed, $u_I \mapsto \Phi(t, u)$ and $u_I \mapsto \psi(t, u)$ are analytic on $\{u_I : \mathrm{Re}\,u_I < 0,\ (t, u) \in \mathcal Q\}$;
7. if $(t, u) \in \mathcal Q$ and $w \in \mathcal U$ with $\mathrm{Re}\,u \le \mathrm{Re}\,w$, then $(t, \mathrm{Re}\,w) \in \mathcal Q$, $|\Phi(t, u)| \le \Phi(t, \mathrm{Re}\,w)$ and
   $\mathrm{Re}\,\psi(t, u) \le \psi(t, \mathrm{Re}\,w)$.

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)
- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)

## Proof depends on

None among the pages here beyond the extension lemma, whose statement this page already uses.

The source proves 1–4 and 7 from the extension lemma, $|f_u| \le 1$ on $D$ exactly for $u \in \mathcal U$, the Markov property and the law of iterated
expectations. Items 5 and 6 are derived here from the extension lemma. Item 5 is part of the
extension lemma's statement (the extension is continuous), where its derivation is written out. For item 6, with $t$ and the other
components fixed, $g(u_I) = \mathbb E^x[f_u(X_t)]$ has complex partial derivatives in each $u_i$, $i \in I$, on $\{\mathrm{Re}\,u_I < 0\}$: the difference quotients
of $e^{\langle u, X_t\rangle}$ in $u_i$ are bounded, for $u$ in a compact subset and small increments, by $C X^i_t e^{-aX^i_t} \le C/(ae)$ for some $a > 0$ (the
$J$-components contribute modulus $1$), and they converge pointwise,
so the derivatives exist by dominated convergence as in the derivative lemma, and they are continuous. A continuous function that is
holomorphic in each variable separately is holomorphic (Osgood's lemma), so $g$ and $\Phi = g|_{x=0}$ are holomorphic in $u_I$, and so is
$e^{\langle x, \psi\rangle} = g/\Phi$ where $\Phi \ne 0$. Each $\psi_k$ is a continuous logarithm of the holomorphic, nowhere-zero function
$e^{\psi_k} = g|_{x=e_k}/\Phi$, hence holomorphic. Osgood's lemma, the holomorphy of a continuous logarithm of a holomorphic function, and the
mean value inequality used for the bound are not linked from this page.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 2, Proposition 2.9 and its proof. Read in the publisher's free-to-read published version.
