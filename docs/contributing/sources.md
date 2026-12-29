# Sources and credits

ATLAS publishes only its authors' own words: page statements and Remarks, Lean
docstrings and comments, titles, wiki and README text, and the bodies of
issues, PRs and reviews. A source supplies the mathematics and the
credit, not the wording.

## Using a source

- Quote or paraphrase only a work you have read yourself, at the locator you
  give, working from its exact passages; credit a result you know only through
  another work to the work you read, which names where it comes from. Invent no
  statement, motivation, proof, dependency, citation or attribution the sources
  do not support: existing Lean docstrings and comments locate code but never
  replace the source.
- Paraphrase, and credit the source with a bare citation: authors, title,
  venue, year and an exact locator (theorem, section, equation or page). A
  cited work's title, inside its citation, is credit, not quotation.
- Copy text verbatim, however short, only from a source in the public domain
  or under a permissive license, such as CC BY, CC BY-SA or CC0 for text and
  Apache, MIT or BSD for code, naming the license and the source beside it as the
  UnsolvedMath credits do, and list a dataset used this way in `NOTICE`:

  ```text
  Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
  `OWR-1453-004`), CC BY 4.0.
  ```

  A credit to a record of a `NOTICE`-listed dataset may omit the dataset's
  authors and, where the dataset names one, its holder. Keep the record,
  dataset, version, license and any original source it names.
- Copied or adapted code keeps its notice and license
  ([Copyright headers](code-style.md#copyright-headers)).
- Do not read, quote or rely on works on the maintainers' unpublished
  exclusion list. If a reviewer or maintainer tells you a work is excluded,
  remove what you took from it and do not open it.

Before submitting, check the whole change, including pull-request text:
every sourced claim has a bare citation and exact locator, and every verbatim
copy is permitted and names its source and license. Reviewers request changes
if any of these checks fails.

## Citing papers and books

First look for the edition in `graph/references/` and reuse its key if it's already there.
Adding an entry changes the wiki, so the PR must meet the
[graph PR requirements](working.md#graph-prs).

Give each cited edition one BibTeX entry, as its own file
`graph/references/<key>.bib` (`python3 scripts/graph/fragments.py new bib FILE`
writes it from the entry in FILE): stable key (ASCII letter, then ASCII
letters, digits, hyphens or underscores) and a public `url` on its own line
(versioned when numbering/pagination varies); reuse the key across
locations.

The entry carries the publication details, venue and year included. A declaration
docstring gives the author, title and exact locator, and links the entry by its key, in a
separate `Source:` paragraph with the locator in parentheses (the wiki generator moves it
to **Sources** and links keys):

```markdown
Source: [L. Tóth, *Proofs, generalizations and analogs of Menon's identity: a survey*
(§1.1, (1.2), p. 3)][toth2021menon].
```

Module `## References` sections use the same `[Author, *Title* (Location)][key]`
form (location optional for a whole work). Other reference links stay as
written; Markdown outside this pipeline (e.g. PR descriptions) uses ordinary
links unless self-defined.

## What settles a claim

Every clause added or changed on a planned page (no Lean link, held pages
included) rests on a settling source, except the main result of an
[own result](#own-results-with-no-lean), whose proof review checks instead.
Review enforces this for each clause whose mathematics the PR adds or changes:

- Refereed work, published books/monographs, accepted theses, and fixed-version
  specifications settle what they prove, define or specify. Fixed-version
  curated references (the Stacks Project, surveys, lecture notes) settle what
  they present as established, unless its only proof is unrefereed.
- A complete, checked Lean proof settles exactly what it proves: no `sorry`
  and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The
  required build checks that here; elsewhere require a fixed-version public
  library with a documented check of the named Lean statement. Say if it
  covers only a special case or a different form, unless equivalence is shown.
  Never claim Lean proves more than the linked declarations do. A refutation
  settles only the refuted form (and any page statement of which it is a
  special case).
- An accepted unpublished paper settles what it proves when acceptance is
  public and dated: say so (e.g.
  `The arXiv listing states the paper was accepted to <journal> (arXiv:<id>v<k>, listing read <date>).`,
  or journal list and date read), and never call it published.
- Nothing else settles anything (preprints, drafts, talks, blogs, online
  answers, Wikipedia/nLab, problem lists), though pages may cite them beside a
  settling source. Conjectures or open questions stated as such are settled by
  the source posing them.
- Consequences need a source for the implication or their own Lean proof.
  Status lines are dated, state how the result is known and cite fixed-version
  sources.
- A credit to a source, or a locator or claim about it, not verified first-hand
  ends with ` (not read; unverified)` right after the full locator (or before
  the clause's final punctuation if none). This marks verification, not a
  judgment. For a maintainer-listed work, it is required, read or not,
  exactly when the credit was
  first written after listing and the same person (agents under their account
  included) has no earlier GitHub-dated record crediting that work before
  listing (PR, review or merge); maintainers apply this in review.
- Omit a new planned page until its statement is settled (for an
  [own result](#own-results-with-no-lean), by its reviewed proof). Unchanged
  clauses stay, as does what a PR needs to hold back or unlink a declaration.
  Do not hold up an unchanged clause or the restatement a hold or unlink needs.
  Reviewers may open a page-problem issue for unsettled clauses; status updates
  to approved PRs go in follow-ups without blocking. Folder pages are exempt;
  card folder pages follow [Cards](../graph/cards.md).

## Own results with no Lean

A planned page may also state a result its author derives here, which no
source settles and no Lean proves yet:

- The page stays planned and marked `not_ready`
  ([Nodes still to expand](../graph/pages.md#nodes-still-to-expand)).
- Its citation credits each source only for the definitions or conventions it
  supplies, and says the main result is derived here.
- The proof goes in the PR description, not on the page, and review checks it
  as part of its verdict, so the statement rests on a reviewed proof. A proof
  that review cannot verify leaves the PR held or closed, never merged.
- The famous-problem screen still applies: a page whose result would settle, or
  claims progress on, a well-known open problem gets a full [review](reviewing.md)
  before it merges, and its proof must convince that review. So does the judgement of
  significance: the reviewer decides whether the result deserves a page of its
  own, as a statement of interest in itself rather than a step used only inside
  its proof, a routine special case, or a restatement of an existing page.
- A later formalisation links the page as usual.
