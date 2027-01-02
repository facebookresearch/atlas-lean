# Size bound for a difference of postings lists

For any postings lists `xs` and `ys` of documents (no duplicate-free assumption needed), the
number of documents in `xs` but not in `ys` is at most `xs.length +
ys.length`.
