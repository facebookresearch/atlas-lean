# Delimited release

Let security levels carry a relation $\sqsubseteq$, let a policy $\Gamma$ assign a level to each variable of IMP, and let $\ell$ be an observer level; write $\sigma_1 =_\ell \sigma_2$ when the stores $\sigma_1$ and $\sigma_2$ are low equivalent at $\ell$. Let $c$ be an IMP command with declassification annotations: an ordinary IMP command, its erasure, together with marked occurrences $\mathrm{declassify}(e_1), \dots, \mathrm{declassify}(e_k)$ of arithmetic or Boolean expressions in it, the *escape hatches*. The command satisfies *delimited release* for $\Gamma$ at $\ell$ if for all initial stores $\sigma_1 =_\ell \sigma_2$ such that $\llbracket e_i \rrbracket \sigma_1 = \llbracket e_i \rrbracket \sigma_2$ for every $i$, whenever the erased command terminates from both, in the final stores $\sigma_1'$ and $\sigma_2'$, then $\sigma_1' =_\ell \sigma_2'$. Every marked occurrence counts, including one in a branch that never runs.

## Remarks

Sabelfeld and Sands (Section 2.1, paragraph "Delimited release") state the property for public and secret data: a program satisfies delimited release if, for any initial memory state $s$ and any state $t$ obtained by varying a secret part of $s$, if the value of all escape-hatch expressions is the same in both $s$ and $t$, then the publicly observable effect of running the program in $s$ and $t$ is the same. That is the case of two levels, public below secret, and an observer at the public level. With no escape hatches, delimited release is [termination-insensitive noninterference for final stores](delimited-release-nil-iff.md); a pair of initial stores from which a run does not terminate imposes no comparison.

The escape hatches form the policy: the definition bounds what may be released, but does not require that the information actually flows
through the declassify expressions. For example, $\mathbf{if}\ \mathrm{true}\ \mathbf{then}\ l := h * h\ \mathbf{else}\ l := \mathrm{declassify}(h * h)$ satisfies
delimited release. Type systems that enforce delimited release, and its relation to the dimensions and principles of declassification, are
separate pages.

## Sources

- A. Sabelfeld and D. Sands, "Declassification: dimensions and principles", *Journal of Computer Security* 17(5):517–548, 2009, <https://www.cse.chalmers.se/~andrei/sabelfeld-sands-jcs07.pdf>: Section 2.1, "What", paragraph "Delimited release" (the definition and the example).
