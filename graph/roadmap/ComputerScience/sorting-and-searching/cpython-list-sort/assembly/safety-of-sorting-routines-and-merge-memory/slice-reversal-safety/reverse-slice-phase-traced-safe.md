# Reverse Slice Phase Traced safe

Every physical `reverse_slice` phase with `0 ≤ lo ≤ hi ≤ slice.entries.size` terminates without exhausting its distance fuel, preserves extent and values mode, and records only in-bounds ordinary accesses (dropping the phase/mode validity restriction is derived here).
