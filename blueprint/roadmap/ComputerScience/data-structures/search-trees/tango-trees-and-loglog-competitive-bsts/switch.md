# Cut-and-optional-join transition of the tango state

Both states represent `P`,
parameterized by a supplied child address `child`. The component `a` of the old state containing
`parent` is cut at the depth of `parent` into `upper` and `lower` with correct caches; the detached
suffix is `lower` unless its path is empty. With `child = none`, the new state replaces `a` by
`upper` and the detached suffix. With `child = some address`, the old component `b` starting there
joins `upper` into `result`, and the new state replaces `a` and `b` by `result` and the detached
suffix. It does not itself require a preferred child to change, nor `child` to be an immediate or
preferred child of `parent`; `AccessExecution` supplies the new preferred child, and
`TangoTree.access_correct` separately requires exactly the changed parents.
