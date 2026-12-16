---
name: atlas-quoting-sources
description: Use when writing or reviewing text that draws on a source, before you copy any of its words.
---

# Write in your own words

Everything ATLAS publishes is written in its authors' own words: page
statements and Remarks, Lean docstrings and comments, page and section titles,
wiki and README text, and the bodies of issues, pull requests and reviews. A
source supplies the mathematics and the credit, not the wording.

## Copy text only under a permissive license

- Copy text verbatim only from a source that is in the public domain or under a
  permissive license, such as CC BY, CC BY-SA or CC0 for text, and Apache, MIT
  or BSD for code. Next to the copied text, name the license and attribute the
  source, in the form of the existing UnsolvedMath credits:

  ```text
  Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
  `OWR-1453-004`), CC BY 4.0.
  ```

  A dataset used this way is also listed in `NOTICE`.
- Copy no text verbatim from any other source, however short the passage.
  Paraphrase it and credit the source with a bare citation: authors, title,
  venue, year and an exact locator (theorem, section, equation or page). The
  title of a cited work, inside its citation, is part of the credit, not a
  quotation.
- Code copied or adapted from another project keeps its notice and license, as
  [code style](../../../docs/contributing/code-style.md#copyright-headers) says.

## Use only what you have read

- Quote or paraphrase only a work you have read yourself, at the locator you
  give. A result you know only through another work is credited to the work you
  read, which names where it comes from.
- The maintainers keep a list of sources that must not be read, quoted or relied
  on; it is not published. If a reviewer or maintainer tells you a work is
  excluded, remove what you took from it and do not open it.

## Before you submit

Check the whole change, pull request text included:

- no passage copied from a source without a permissive license;
- every verbatim copy names its license and its source;
- every claim taken from a source carries a bare citation with an exact locator.

Reviewers check the same three points and request changes when one fails.
