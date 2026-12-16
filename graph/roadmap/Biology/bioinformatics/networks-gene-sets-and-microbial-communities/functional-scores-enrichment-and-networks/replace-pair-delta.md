# Replace pair delta

In a fixed trace with prefix `pre` and suffix `post`, changing the partner of `a` from
`c` to `b` changes the score by `w a.2 * (pairScore a.1 b.1 - pairScore a.1 c.1)`.
Neither the sign of `w` nor the adjacent gap runs are restricted.
