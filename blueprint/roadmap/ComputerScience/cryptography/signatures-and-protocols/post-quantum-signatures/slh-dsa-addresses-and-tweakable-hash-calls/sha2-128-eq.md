# SHA2-128 call equations

All addressed inputs use 48 zero bytes after the seed
and the compressed address before the input; SHA-256 and HMAC-SHA-256 results are truncated
on the right. The message hash instead expands the untruncated digest with its prefix.
