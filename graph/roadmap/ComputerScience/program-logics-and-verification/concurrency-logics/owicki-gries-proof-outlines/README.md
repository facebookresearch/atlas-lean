# Proof outlines and interference freedom

A component proof outline pairs an optional annotated command with a state
postcondition. A terminated component has no command and retains its
postcondition. The pair does not include a proof of local correctness.

## Idea

Local correctness checks one outline at a time. Interference freedom
checks what the actions of each live component do to the postcondition
and command assertions of each other component.

## Statements

- [Component proof outline](component-proof-outline.md)
- [Annotated commands](annotated-commands.md)
- [First annotation](first-annotation.md)
- [Assertions in an annotated command](assertions-in-an-annotated-command.md)
- [Atomic actions of an annotated command](atomic-actions-of-an-annotated-command.md)
- [Local correctness of an outline](local-correctness-of-an-outline.md)
- [Non-interference with an assertion](non-interference-with-an-assertion.md)
- [Interference freedom of proof outlines](interference-freedom-of-proof-outlines.md)

## Remarks

An *annotated command* over a state set $\Sigma$ is built from annotated basic actions $\{r\}\,\mathbf{basic}\ f$, sequencing,
annotated conditionals $\{r\}\,\mathbf{if}\ b\ \mathbf{then}\ c_1\ \mathbf{else}\ c_2$, annotated loops $\{r\}\,\mathbf{while}\ b\ \{\mathit{inv}\}\ \mathbf{do}\ c$ and
annotated atomic regions $\{r\}\,\mathbf{await}\ b\ \mathbf{then}\ C$, with assertions $r, \mathit{inv}, b \subseteq \Sigma$. Its *assertions* are all the
annotations it contains, and its *atomic actions* are the pairs $(r, \mathbf{basic}\ f)$ for its annotated basic actions and
$(r \cap b, C)$ for its annotated atomic regions.

- A *proof outline* for a component is a pair $(c, q)$ of an annotated command and a postcondition. Write $\mathrm{pre}(c)$ for the
  first annotation of $c$: the annotation of $c$ itself, and of $c_1$ for a sequence $c_1; c_2$. The proof outline is *locally correct*,
  written $\vdash c\ q$, when this is derivable by the rules
  - $\vdash \{r\}\,\mathbf{basic}\ f\ \ q$ if $r \subseteq \{s \mid f(s) \in q\}$;
  - $\vdash c_1; c_2\ \ q$ if $\vdash c_1\ \mathrm{pre}(c_2)$ and $\vdash c_2\ q$;
  - $\vdash \{r\}\,\mathbf{if}\ b\ \mathbf{then}\ c_1\ \mathbf{else}\ c_2\ \ q$ if $r \cap b \subseteq \mathrm{pre}(c_1)$, $r \setminus b \subseteq \mathrm{pre}(c_2)$, $\vdash c_1\ q$ and $\vdash c_2\ q$;
  - $\vdash \{r\}\,\mathbf{while}\ b\ \{\mathit{inv}\}\ \mathbf{do}\ c\ \ q$ if $r \subseteq \mathit{inv}$, $\mathit{inv} \cap b \subseteq \mathrm{pre}(c)$, $\vdash c\ \mathit{inv}$ and $\mathit{inv} \setminus b \subseteq q$;
  - $\vdash \{r\}\,\mathbf{await}\ b\ \mathbf{then}\ C\ \ q$ if the partial-correctness triple $\{r \cap b\}\, C\, \{q\}$ is valid for the sequential, unannotated body $C$;
  - $\vdash c\ q'$ if $\vdash c\ q$ and $q \subseteq q'$.

## Sources

- L. Prensa Nieto, *Hoare Logic for Parallel Programs*, Isabelle/HOL theory library (HOL-Hoare_Parallel), document of May 23, 2024, Sections 1.1, 1.3 and 1.4 (annotated commands, assertions, atomics, the rules of ann-hoare, interfree-aux, interfree).
- S. Owicki and D. Gries, "An axiomatic proof technique for parallel programs I", *Acta Informatica* 6(4):319–340, 1976.
- K. R. Apt, F. S. de Boer and E.-R. Olderog, *Verification of Sequential and Concurrent Programs*, 3rd ed., Springer, 2009.
