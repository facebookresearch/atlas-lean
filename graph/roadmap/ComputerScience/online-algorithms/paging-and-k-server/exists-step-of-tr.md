# Exists step of Tr

For `k ≥ 1`, a legal cache transition with capacity `k` on the `k + 1` pages,
from a duplicate-free cache `before` whose pages all hold a server of the
configuration `C`, is mirrored by a configuration `C'` with a server at the
request, a server on every page of the new cache, and matching distance from
`C` on the uniform metric on the `k + 1` pages at most 1 on a miss and 0 on a
hit. A miss may cost 0, for instance when a server already sits on the
requested page.
