# Stating and proving a result

A page of the ATLAS graph states one result in words and links at most one
Lean declaration stating it
([Pages and declarations](../graph/README.md#pages-and-declarations)).
**Lean checks a proof against the statement written in Lean, not against the
intended claim.** So the work has two halves: state the page's result exactly,
then prove that statement without changing it. Authors check both before handing
work in, and reviewers check them again. These rules hold however the work is
handed in; for a GitHub pull request, see
[Working on a pull request](working.md).

## Mathematical faithfulness

A page states the triangle inequality: in a metric space, the distance from
`a` to `c` is at most the distance from `a` to `b` plus the distance from `b`
to `c`. This declaration compiles and still proves the wrong claim:

```lean
theorem detour {X : Type*} [MetricSpace X] (a b c : X) (h : b = a) :
    dist a c ≤ dist a b + dist b c := by
  simp [h]
```

The page never assumes `b = a`. With `h`, the theorem claims only
`dist a c ≤ dist a a + dist a c`, and since the proof uses `h`, the
unused-hypothesis checks below pass it. Only reading the statement against
the page catches it. Without `h`, the statement is the page's, and Mathlib's
triangle inequality proves it:

```lean
theorem triangle {X : Type*} [MetricSpace X] (a b c : X) :
    dist a c ≤ dist a b + dist b c :=
  dist_triangle a b c
```

The pair is only an illustration: since Mathlib already proves this result, a
real task reuses `dist_triangle` instead of adding a copy.

| Check | Question |
| --- | --- |
| Focused `lake build` | Does Lean accept each step? (A `sorry` only warns.) |
| `#print axioms detour` | Does the proof rest only on `propext`, `Classical.choice` and `Quot.sound`? |
| `autoform check graph` and `autoform audit graph`, with `--lean-root .` | Do the pages and links follow the graph's format and match the project's Lean names and kinds? |
| Statement review | Does the declaration say what the page says? Here `h` makes it a special case of Mathlib's `dist_triangle`. |

Check every statement this way; a reviewer reports each failure as a finding.

- Verify clause by clause against the intended claim: binders, quantifier
  order and dependencies, domains, coercions, hypotheses (finiteness and
  nonemptiness included), endpoints, indexing, constants, conclusions, logical
  direction, and the definitions, comments and metadata involved. Read the
  source passage itself: a docstring is no substitute, and a comment that
  excuses a deviation does not make it acceptable.
- Unfold new helper definitions. Vacuous, contradictory, tautological,
  stronger or weaker encodings are wrong: structures assuming the conclusion
  or carrying unconstrained data, classes without real instances, abstract
  stand-ins not proved equal to the quantities the source names, or a `def`
  of a proposition offered as proof.
- Unused proof hypotheses are findings (`unusedVariables`,
  `unusedSectionVars`, or `#lint only unusedArguments in <Module>` after
  `import <Module>`, which skips `_`-prefixed names). If the source derives
  the hypothesis, restate the theorem to conclude what the source concludes.
  If a section `variable` brings it in, `omit` it. If the result holds without
  it, prove the source's statement from the general one. Keep a hypothesis the
  source states but Lean does not need (e.g. `y n ≠ 0` with `x / 0 = 0`);
  prefix its name with `_` and explain why in the docstring.
- Check names, docstrings, provenance and pages for overclaims or omitted
  cases (e.g. check the nonnegativity or normalisation needed to interpret a
  formula as a probability or expectation). Use concrete witnesses and
  boundary probes when they resolve a real concern.

## Statement and proof tasks

A task gives you a page and asks for one of two things:

- **Statement task:** state the page's result in Lean. If you leave it unproved, add it as
  a target in `WantedExt`, as [its README](../../library/WantedExt/README.md) says.
- **Proof task:** prove the statement already there without changing it, in the
  [library whose role fits the result](code-style.md#library-roles).

Either way:

- Match the page's result exactly: add no hypothesis, drop no conclusion.
- Before adding any declaration other than the statement your task asks for
  (a helper), search pinned Mathlib, the
  [wiki](../graph/pages.md#searching-the-wiki), `main` and open pull requests
  by name and result, and import existing ones. Nothing reserves a helper's
  name, so duplicate helpers collide when they land. If two of your changes
  share a helper, put it in one and build the other on it.
- Name every new instance (`instance instFooBar : …`) and add no uses of
  deprecated declarations.
- Retire every `WantedExt` target statement your work proves, under any name
  ([WantedExt/README.md](../../library/WantedExt/README.md)).
- Docstrings, and declarations you rename, move, remove or restate, follow
  [Changed declarations](working.md#changed-declarations).
- Finish with a [focused `lake build`](../using-atlas-lean.md#building-a-checkout) of your
  module and `#print axioms` of your declaration. Settle each unused hypothesis
  ([Mathematical faithfulness](#mathematical-faithfulness)).
- If the breakdown is wrong (missing prerequisite, needed change on another
  page), don't edit the graph: say so when you hand the work in. For a GitHub
  contribution, note it in the PR or a
  [page-problem issue](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml).

Cite and credit as [Sources and credits](sources.md) says; place and write
code as [Code style](code-style.md) says. For a GitHub pull request, continue with
[Handing it in](working.md#handing-it-in).
