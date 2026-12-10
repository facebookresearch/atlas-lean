# The register computes the CRC encoder

With generator below `2^r`, the codeword of `bytesPoly bytes` for the
generator `X^r + regPoly r P` is the message shifted up by `r` followed by the register run from
zero over `bytes`.
