# Offline minimum for repeated requests to the root

Let `start` be a strict full BST
on `n > 0` keys with root `key`. For a list of `m` requests, all to `key`, the normalized
offline minimum from `start` is `cost` if and only if `cost = m`. A plan attaining the
minimum performs no primitive operations and pays one unit per request, so it costs zero
when `m = 0`.
