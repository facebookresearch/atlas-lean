# Shared functionalities and subroutine respecting protocols

In the generalized UC framework, an execution is a system of instances of interactive Turing machines (ITIs). Each ITI is identified by a party identifier $\mathrm{pid}$ and a session identifier $\mathrm{sid}$; the ITIs running the same code with the same $\mathrm{sid}$ form one session, or *instance*, of that protocol. For simplicity, distinct sessions are assumed to have distinct session identifiers.

- A *shared functionality* $\bar{\mathcal{G}}$ is an ideal functionality ([UC emulation](../uc-emulation.md)) that may also accept inputs from ITIs with arbitrary session identifiers, so that it can interact with more than one protocol session. Its session identifier has the form $\# \Vert \mathit{shsid}$, where the symbol $\#$ occurs only in the session identifiers of shared functionalities, and its party identifier is $\#$.
- An ITI $M$ is a *subroutine* of an ITI $M'$ if $M'$ gives inputs to $M$ that $M$ does not ignore, or if $M$ gives outputs to $M'$. The *sub-parties* of a protocol $\pi$ are the private subroutines (excluding shared functionalities at every recursion level) of the ITIs running $\pi$ and, recursively, the subroutines of its sub-parties.
- A protocol $\pi$ is *$\bar{\mathcal{G}}$-subroutine respecting* if the parties of an instance of $\pi$ and, recursively, all their private sub-parties invoke no shared functionality except one instance of $\bar{\mathcal{G}}$, and no sub-party of an instance of $\pi$ gives output to, or receives input from, an ITI that is neither a party nor a sub-party of that same instance, with the single exception of communication with that instance of $\bar{\mathcal{G}}$.
- A protocol that is $\bar{\mathcal{G}}$-subroutine respecting when $\bar{\mathcal{G}}$ is the null functionality, which generates no output, is *subroutine respecting*.

## Remarks

The source's claims beyond the statement above. By uniqueness of session identifiers, when an instance of $\pi$ runs with session identifier $\mathrm{sid}$, every ITI with session identifier $\mathrm{sid}$ runs $\pi$ or is a sub-party of $\pi$ (Section 2.2.3, p. 17). Both subroutine respecting protocols and EUC emulation can also be defined with respect to several shared functionalities at once (Section 2.2.3, p. 18).

## Depends on

- [UC emulation](../uc-emulation.md)
- [Interactive machines, linking and the single-token execution model](uc-interactive-machines.md)

## Proof depends on

None.

## Sources

- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", *Theory of Cryptography (TCC 2007)*, LNCS 4392, Springer, 2007, pp. 61–85, Section 2, p. 69 (subroutine respecting protocols) and p. 71 (shared functionalities and $\bar{\mathcal{G}}$-subroutine respecting protocols, described informally; the formal definitions are left to the full version) ([DOI 10.1007/978-3-540-70936-7_4](https://doi.org/10.1007/978-3-540-70936-7_4)).
- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", full version dated 3 October 2007, Section 2.2.1, p. 13 (ITIs and sessions), Section 2.2.2, pp. 15–16 (shared functionalities), Section 2.2.3, p. 17 (subroutines, sub-parties and $\bar{\mathcal{G}}$-subroutine respecting protocols) and Section 2.2.4, p. 20 (the null functionality); authors' copy: <https://cs.nyu.edu/~dodis/ps/uc-global.pdf>.
