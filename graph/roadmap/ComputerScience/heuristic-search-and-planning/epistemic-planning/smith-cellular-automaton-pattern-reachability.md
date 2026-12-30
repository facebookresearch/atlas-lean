# Pattern reachability for Smith's cellular automaton is undecidable

**Theorem.** There exist a fixed 18-symbol alphabet $\Sigma$ with a distinguished blank $\square$, a fixed local rule $f:\Sigma^3\to\Sigma$ with $f(\square,\square,\square)=\square$, and a fixed two-symbol word $h_{\mathrm{Smith}}\in\Sigma^2$ containing a nonblank symbol, with the following property. Given a finite word $\alpha$ over $\Sigma$, it is undecidable whether some synchronous iterate of the configuration that places $\alpha$ starting at cell $0$ and is blank elsewhere contains $h_{\mathrm{Smith}}$ as a contiguous block. A synchronous step replaces the symbol at each cell $k\in\mathbb Z$ with $f$ applied to the old symbols at cells $k-1,k,k+1$, in that order. The initial configuration counts as the zeroth iterate.

## Proof depends on

- Smith's blank-background simulation of Turing machines and Minsky's universal Turing machine, as used in §3.1 of the cited paper.

## Expansion

Smith's simulation uses $m+2n$ symbols for a Turing machine with $m$ tape symbols and $n$ states. The cited paper applies it to Minsky's four-symbol, seven-state universal machine, giving $4+2\cdot 7=18$ symbols. Its Theorem 1 gives the undecidable reachability problem for a fixed word on this automaton. Footnote 5 identifies the word as $q_3 0$ in Minsky's notation: it consists of the machine-state symbol $q_3$, which is distinct from the blank, followed by the tape symbol denoted $0$.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat, and François Schwarzentruber, “Small Undecidable Problems in Epistemic Planning,” *IJCAI 2018*, pp. 4780–4786, <https://ijcai.org/proceedings/2018/0664.pdf>, §3.1, Definitions 5–6, Theorem 1, and footnote 5 (p. 4782).
