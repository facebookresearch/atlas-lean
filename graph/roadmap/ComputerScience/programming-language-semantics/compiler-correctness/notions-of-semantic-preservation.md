# Notions of semantic preservation

Let a source language and a target language share a set $\mathrm{Obs}$ of observable behaviors, with a set $\mathrm{Wrong} \subseteq \mathrm{Obs}$ of going-wrong behaviors, and let their semantics associate with each program a set of behaviors; write $S \Downarrow B$ when $B$ is a behavior of program $S$. In Leroy's setting the behaviors are termination, divergence and going wrong on an undefined computation, together with the traces of input-output operations performed. A program $S$ is *safe* if none of its behaviors is in $\mathrm{Wrong}$. For a source program $S$ and a target program $C$, for instance a compilation of $S$:

- *bisimulation*: $S \Downarrow B \iff C \Downarrow B$ for all $B$;
- *backward simulation*: $C \Downarrow B \implies S \Downarrow B$ for all $B$; *for safe programs*, the same under the hypothesis that $S$ is safe;
- *forward simulation*: $S \Downarrow B \implies C \Downarrow B$ for all $B$; *for safe programs*, the same for all $B \notin \mathrm{Wrong}$;
- *preservation of a specification* $\mathrm{Spec}$, a set of behaviors disjoint from $\mathrm{Wrong}$: if every behavior of $S$ is in $\mathrm{Spec}$, so is every behavior of $C$;
- *preservation of safety*: if $S$ is safe, so is $C$.

These are properties of the pair $(S, C)$; none of them is required of a compiler by the definition.

## Remarks

The source's claims beyond the statement above. Leroy's semantics "associate one or several observable behaviors $B$ to $S$ and $C$", and he calls $C$ deterministic "if it admits only one observable behavior ($C \Downarrow B_1 \wedge C \Downarrow B_2 \Longrightarrow B_1 = B_2$)". He writes: "In this case, it is easy to show that “forward simulation” implies “backward simulation”, and “forward simulation for safe programs” implies “backward simulation for safe programs”. The reverse implications hold if the source program is deterministic." ([Backward of forward of source nonempty of target subsingleton](backward-of-forward-of-source-nonempty-o.md), [Safe Backward of safe Forward of source nonempty of target subsingleton](safe-backward-of-safe-forward-of-source.md), [Forward of backward of target nonempty of source subsingleton](forward-of-backward-of-target-nonempty-o.md), [Safe Forward of safe Backward of target nonempty of source subsingleton](safe-forward-of-safe-backward-of-target.md)); "It is easy to show that “backward simulation for safe programs” implies “preservation of a specification” for all specifications Spec." ([Preserves Spec of safe Backward](preserves-spec-of-safe-backward.md)); and "A special case of preservation of a specification, of considerable historical importance, is the preservation of type and memory safety" ([Preserves Safety iff](preserves-safety-iff.md)) (Section 2.1). His Figure 2 also has bisimulation implying forward and backward simulation ([Bisimulation iff](bisimulation-iff.md)), and each of these implying its version for safe programs ([Safe Backward of backward](safe-backward-of-backward.md), [Safe Forward of forward](safe-forward-of-forward.md)).

## Sources

- X. Leroy, "A formally verified compiler back-end", *Journal of Automated Reasoning* 43(4):363–446, 2009, <https://xavierleroy.org/publi/compcert-backend.pdf>, Section 2.1, Definitions 1–7 and Figure 2
