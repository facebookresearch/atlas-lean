# Epistemic planning over finite S5 models is undecidable with one fixed action

**Theorem.** Fix the agents $Ag=\{a,b\}$ and the available propositions $AP=\{p_1,\ldots,p_5,\heartsuit\}$. There exist a pointed S5 action $F$ and an epistemic formula $\psi$, both over this signature, for which the following problem is undecidable: given a finite pointed S5 state $S$ over this signature, determine whether there is an integer $m\ge 0$ such that $S\otimes F^m$ is defined and satisfies $\widehat C_{Ag}\psi$. Here $S\otimes F^m$ denotes $m$ successive product updates by $F$, each of which must be applicable, and $S\otimes F^0=S$. The modality $\widehat C_{Ag}\psi$ holds at the actual world if some world reachable by zero or more steps along either agent's relation satisfies $\psi$. Neither the action nor the goal is part of the input.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)

## Proof depends on

- [Finite linear epistemic states](finite-linear-epistemic-state.md)
- [Finite linear update simulates a cellular automaton step](finite-linear-update-simulates-cellular-step.md)
- [The modal word test on a finite linear state](finite-linear-modal-word-test.md)
- [Pattern reachability for Smith's cellular automaton is undecidable](smith-cellular-automaton-pattern-reachability.md)

## Expansion

Choose a five-bit code for Smith's 18-symbol alphabet with the blank coded as all zeroes. Take $F$ to be the action supplied by the update lemma for Smith's local rule, and take $\psi=\operatorname{wenc}(h_{\mathrm{Smith}})$, the modal word test for the fixed halting word. Neither choice depends on the input word.

Given an input word $\alpha$ for the cellular automaton, append zero to three blanks so that the resulting length $L$ is congruent to $3$ modulo $4$. Place the padded word on the interval from $-(L-1)/2$ to $(L-1)/2$ and fill all other cells with blanks, obtaining a configuration $c_0$. Padding by blanks and translating the configuration do not change pattern reachability. Set $n=(L+3)/2$; this is odd and leaves two blank cells at each end of the interval from $-n$ to $n$. Thus the finite linear input $S_n(c_0)$ is effectively computable. If $c_t$ is the configuration after $t$ automaton steps, induction using the update lemma identifies the state after $t$ updates with $S_{n+2t}(c_t)$, preserving its actual world.

Write $N=n+2t$ for the interval radius at step $t$. The word $h_{\mathrm{Smith}}$ has length two and contains a nonblank symbol. If it occurs starting at cell $k$, some $j$ equal to $k$ or $k+1$ is nonblank, so $-N+2\le j\le N-2$. In particular, both $k$ and $k+2$ lie in the interval. This last bound matters because the modal test makes a rightward step even after reading the last letter. The word-test lemma now gives the test at world $k$; conversely, a world passing the test gives an occurrence in $c_t$. Every world on the chain is reachable from world $0$, so the fixed goal holds after exactly those numbers of updates at which the halting word occurs. This gives a reduction from the undecidable pattern-reachability problem.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat, and François Schwarzentruber, “Small Undecidable Problems in Epistemic Planning,” *IJCAI 2018*, pp. 4780–4786, <https://ijcai.org/proceedings/2018/0664.pdf>, §3.1, Theorem 1 and footnote 5; §3.2, finite linear states and the input encoding; §3.3, Theorem 2 and Corollary 1.
