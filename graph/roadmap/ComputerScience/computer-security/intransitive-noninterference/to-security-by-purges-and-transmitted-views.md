# TO-security by purges and transmitted views

Let $M$ be a deterministic state-observed machine with initial state $s_0$, actions $A$ and domains $D$. Let $\rightarrowtail$ be a reflexive relation on $D$, not necessarily transitive. Write $s_0\cdot\alpha$ for the state after the word $\alpha$ and $\mathrm{obs}_u$ for the observation of domain $u$. Use the ordinary $\mathrm{purge}(\alpha,u)$, which keeps precisely the actions whose domains may interfere directly with $u$, not the intransitive purge.

Then $M$ is TO-secure for $\rightarrowtail$ **if and only if** the following holds for every $u\in D$ and all $\alpha,\beta\in A^*$, including empty words:

$$
\begin{aligned}
&\mathrm{purge}(\alpha,u)=\mathrm{purge}(\beta,u)\\
&\quad\text{and}\quad
\mathrm{tview}_v(\alpha)=\mathrm{tview}_v(\beta)
\quad\text{for every }v\in D\setminus\{u\}\text{ with }v\rightarrowtail u\\
&\qquad\Longrightarrow\quad
\mathrm{obs}_u(s_0\cdot\alpha)=\mathrm{obs}_u(s_0\cdot\beta).
\end{aligned}
$$

The transmitted-view test excludes $u$ itself and is vacuous if no other domain may interfere with $u$. The purge still includes $u$'s own actions.

## Depends on

- [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md)
- [Purge of an action sequence](../information-flow/purge.md)
- [Possibly transmitted view of a domain](possibly-transmitted-view.md)

## Proof depends on

None.

## Sources

- S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, [*The Complexity of Intransitive Noninterference*](https://cgi.cse.unsw.edu.au/~meyden/research/complexity-ini.pdf), IEEE Symposium on Security and Privacy, 2011, authors' copy, §§II.A–C (policy, machine and purge) and II.F, Definition 4 and Proposition 1, PDF p. 8 (equivalence, credited there to van der Meyden). Views use the post-action convention specified on the linked pages.
- The same authors, [*Complexity and Unwinding for Intransitive Noninterference*](https://arxiv.org/pdf/1308.1204v1), arXiv:1308.1204v1, 2013, §2.6, Proposition 1, p. 14 (restatement); §5.5, proof of Theorem 4, pp. 33–34 (use of the observations after index guesses).
- R. van der Meyden, [*What, Indeed, Is Intransitive Noninterference?*](https://doi.org/10.1007/978-3-540-74835-9_16), ESORICS 2007, §3, Proposition 1 (not read; unverified).
- R. van der Meyden, [*What, Indeed, is Intransitive Noninterference? (Preliminary Report)*](https://cgi.cse.unsw.edu.au/~meyden/research/rw2.pdf), University of New South Wales, §3, Proposition 1, PDF p. 9 (parallel statement); Example 1, PDF p. 6 (post-action observations in the example). This report is not the basis for the result.
