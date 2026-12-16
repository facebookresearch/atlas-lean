# Fresh names

`freshList k s` is a list of `k` distinct names outside `s`, each chosen by
`HasFresh.fresh`. Its length, distinctness and avoidance of `s` are proved below, before
`D.succ_iff_elabStep`, which uses them.
