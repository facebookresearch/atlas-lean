# Public references in detail

`scripts/checks/check_public_references.py` holds the exact patterns.

## What the check scans

The `public-references` check runs on every pull request, forks included, and
again when its description changes. It scans every outgoing commit's whole
message and headers, every new file version (including ones replaced or
deleted before the tip), new file names, symlink targets, the branch name, and
the pull request's title and description. Content that the base or a public
tip already holds is not scanned again. It never runs code from the pull
request. Git LFS pointers, missing objects, incomplete ranges and reports cut
at 100 findings all fail the check.

Two public forms pass in file contents, commit messages and pull request text:
a citation the checker recognizes (a DOI under a listed publisher prefix, a
ScienceDirect article URL, or an exact listed citation), and path-like text
inside the path of an `http(s)` URL with a public-looking host. New citation
forms need a reviewed change to the checker.

## Updating a published branch

For an update to a branch that is already public, also pass its published tip
(`my-branch` below), fetched from the public repository:

```sh
git fetch origin &&
python3 scripts/checks/check_public_references.py \
  --base "$(git rev-parse origin/main)" --head "$(git rev-parse HEAD)" \
  --public "$(git rev-parse origin/main)" \
  --public "$(git rev-parse origin/my-branch)"
```

`--public` takes a full commit SHA, may be repeated, and excludes only Git
history: content, names or symlinks that the push brings back are checked
again. Leave it out for a first push. Pass a new or changed `title`, `body` or
`branch` with `--metadata pr-metadata.json`. The pull request's check takes no
`--public` and scans the whole range from the base, so a local pass does not
waive a CI finding, nor authorize rewriting published history.

## Limits

The check is a backstop, not a guarantee: unfamiliar private references,
encoded data, images and archive contents need the author's review. Public
identifiers can match its patterns: a finding is not proof that an identifier
is confidential. Ask the maintainers about such a case; never disguise the text
or disable the check. Removing a reference from the tip does not erase
published history, so run the check before you push.

Run its tests with
`python3 -m unittest discover -s scripts -p 'test_public_references.py'`.

## Before the check is required

The check stays advisory until maintainers protect the workflows that run it:
a required workflow from a separately protected source, or trusted review and
protection of every workflow definition, the policy and the scanner on the
default branch. They then verify pull request, fork and merge-queue runs
before they make it required.
